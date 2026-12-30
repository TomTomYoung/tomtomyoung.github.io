import {F,metric,blendCam,bytes} from './common.js';
import {Field} from './nerf.js';
import {Splats} from './splat.js';

export const ids=['nerf','gs'];
export const budgets={40:[280,100],56:[900,320],80:[1800,520]};
export const build=(id,data)=>id==='nerf'?new Field(data):new Splats(data);
export function assess(model){
  const {cams,images,size,hold}=model.data;
  const im=model.render(cams[hold],size);
  return {rgb:bytes(im),stat:{step:model.step,...metric(im,images[hold])}};
}
export function preview(model,pos){
  const {cams,size}=model.data;
  return bytes(model.render(blendCam(cams,pos),size));
}
// The same binary layout is used for the published lighthouse and browser exports.
// Header length, UTF-8 JSON metadata, then contiguous Float32Arrays (no executable code).
export function pack(data,models,curves){
  const {size,cams,hold,images}=data;
  const blocks=[...images],records={};
  for(const id of ids)if(models[id]){
    const model=models[id];
    const w=id==='nerf'?model.w:new F(model.points.length*13);
    if(id==='gs')model.points.forEach(({p},i)=>w.set(p,13*i));
    blocks.push(w);records[id]={length:w.length,curve:curves[id]};
  }
  const header=new TextEncoder().encode(JSON.stringify({version:'ALTCG1',size,cams,hold,records}));
  let at=Math.ceil((4+header.length)/4)*4;
  const buf=new ArrayBuffer(at+blocks.reduce((n,x)=>n+x.byteLength,0));
  new DataView(buf).setUint32(0,header.length,true);
  new Uint8Array(buf,4,header.length).set(header);
  for(const a of blocks){new F(buf,at,a.length).set(a);at+=a.byteLength}
  return buf;
}
export function unpack(buffer){
  const check=ok=>{if(!ok)throw Error('学習ファイルの形式が正しくありません。')};
  const n=new DataView(buffer).getUint32(0,true);
  check(n<200000);
  const {version,size,cams,hold,records}=JSON.parse(new TextDecoder().decode(new Uint8Array(buffer,4,n)));
  check(version==='ALTCG1'&&[40,56,80].includes(size)&&Array.isArray(cams)&&cams.length>=4&&cams.length<=48);
  check(Number.isInteger(hold)&&hold>=0&&hold<cams.length);
  const finite=x=>Number.isFinite(x)&&Math.abs(x)<10000;
  for(const cam of cams){
    for(const a of [cam.o,cam.r,cam.d,cam.f])check(Array.isArray(a)&&a.length===3&&a.every(finite));
    check([cam.fx,cam.fy,cam.cx,cam.cy].every(finite)&&cam.fx>0&&cam.fy>0);
  }
  let at=Math.ceil((4+n)/4)*4;
  const read=m=>{const arr=new F(buffer,at,m);at+=4*m;check(arr.every(finite));return arr};
  const data={size,hold,cams,images:cams.map(()=>read(3*size*size)),names:cams.map((_,i)=>'視点 '+(i+1))};
  const models={},curves={};
  for(const id of ids)if(records[id]){
    const {length,curve}=records[id],m=build(id,data);
    check(Array.isArray(curve)&&curve.length>0&&curve.length<=50&&curve.every(r=>Number.isInteger(r.step)&&r.step>=0&&r.step<=2500&&finite(r.psnr)&&finite(r.mse)));
    if(id==='nerf'){
      check(length===m.w.length);m.w.set(read(length));
    }else{
      check(length>0&&length%13===0&&length<=1850*13);
      const params=read(length);
      m.points=Array.from({length:length/13},(_,i)=>({p:params.slice(13*i,13*i+13)}));
    }
    m.step=curve.at(-1).step;models[id]=m;curves[id]=curve;
  }
  check(at===buffer.byteLength&&Object.keys(models).length>0);
  return {data,models,curves};
}
