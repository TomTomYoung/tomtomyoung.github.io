import assert from 'node:assert/strict';
import {Field} from './nerf.js';
import {Splats,composite} from './splat.js';
import {demo} from './demo.js';
import {F,orbit,metric,blendCam,ray,project,normalize,add,mul} from './common.js';
import {fromJSON,fromColmap,squareCamera,manualCams,fileset,correct} from './photos.js';

const near=(a,b,t=1e-5)=>assert.ok(Math.abs(a-b)<t,'Expected '+a+' ≈ '+b);
const data=demo(24),{images,cams,hold,size}=data;
for(const cam of normalize(cams,hold)){
  const [x,y]=project(cam,add(cam.o,mul(ray(cam,.2,.6),2.3)));
  near(x,.2);near(y,.6);
}
const cm=fromColmap('1 PINHOLE 800 600 500 500 400 300','1 1 0 0 0 1 2 3 1 a.jpg\n\n2 1 0 0 0 5 6 7 1 b.jpg\n10 20 -1');
assert.deepEqual(cm[1].o,[-5,-6,-7]);
near(squareCamera(cm[0],800,600).fx,500/600);
const q=fromJSON({camera_angle_x:Math.PI/2,frames:[{file_path:'x',transform_matrix:[[1,0,0,0],[0,1,0,0],[0,0,1,3]]}]});
near(squareCamera(q[0],800,800).fx,.5);
assert.equal(q[0].f[2],-1);
assert.equal(manualCams(11).length,11);
assert.ok(correct(new Uint8Array(64),4,4,4).every(x=>x===0));
await assert.rejects(fileset([{name:'a.png'}]));
await assert.rejects(fileset(['a.png','b.png','c.png','d.png','cameras.txt'].map(name=>({name}))));
assert.equal(blendCam(cams,2.5).f.length,3);

let checks=0,maxRel=0;
function compare(w,g,i,loss,eps){
  const base=w[i];
  w[i]=base+eps;const up=loss(),a=w[i];w[i]=base-eps;const down=loss(),b=w[i];
  w[i]=base;
  const measured=(up-down)/(a-b),error=Math.abs(measured-g[i]);
  const rel=error/Math.max(.0001,Math.abs(measured),Math.abs(g[i]));
  maxRel=Math.max(maxRel,rel);checks++;
  assert.ok(rel<.04,'gradient '+i+' analytical '+g[i]+' numerical '+measured+' rel '+rel);
}
const f=new Field(data),o=cams[1].o,d=ray(cams[1],.52,.45),goal=[.94,.08,.24];
const loss=()=>metric(f.integrate(o,d),goal).mse;
loss();f.backward(d,goal,0,2/3);
for(const [a,b] of [[0,192],[192,208],[208,416],[416,429],[429,2477],[2477,18861],[18861,149933]]){
  let i=a;for(let j=a;j<b;j++)if(Math.abs(f.grad[j])>Math.abs(f.grad[i]))i=j;
  compare(f.w,f.grad,i,loss,.0005);
}
const v=new Splats(data);
const items=v.points.slice(0,2);
items[0].p.set([.13,.08,.2,-1.44,-1.51,-1.32,.02,-.065,.04,-.1,.66,-.85,1]);
items[1].p.set([.04,-.08,-.06,-1.6,-1.51,-1.62,.02,-.02,.05,-.1,-.66,.85,1]);
const testCam=orbit(26,15,44),n=4,target=new F(n*n*3).fill(.9);
const error=()=>metric(composite(items,testCam,n),target).mse;
composite(items,testCam,n,target);
for(const item of items)for(let i=0;i<13;i++)compare(item.p,item.g,i,error,.0015);
console.log(checks+' gradient checks, worst normalized error',maxRel);
for(const model of [Field,Splats]){
  const a=new model(data),b=new model({...data,images:images.map((im,i)=>i===hold?new F(im.length).fill(1):im)});
  const score=()=>metric(a.render(cams[hold],size),images[hold]).psnr;
  const start=score();
  for(let k=0;k<(model===Field?72:35);k++){a.update();b.update()}
  assert.deepEqual(a.render(cams[hold],size),b.render(cams[hold],size),'validation leakage');
  const end=score();
  assert.ok(end>start+1);
  console.log(model.name,'validation PSNR',start,end);
}
