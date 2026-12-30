import {sqrt,pi,tau,cos,sin,max,min,abs,clamp,dot,mul,sub,add,cross,unit,mix,rad} from './geometry.js';
const spheres=[
  [[-.06,-.07,.08],.93,[.07,.47,.51]],
  [[-1.43,-.45,.64],.55,[.96,.27,.09]],
  [[1.39,-.53,.76],.47,[.95,.69,.19]]
];
export function hit(origin,D,limit=1e4) {
  let t=limit,object=-1;
  for(let i=0;i<spheres.length;i++){
    const [C,r]=spheres[i],v=sub(origin,C);
    const b=dot(v,D),det=b*b-dot(v,v)+r*r;
    if(det<=0)continue;
    const s=-b-sqrt(det);
    if(s>.0001&&s<t){t=s;object=i}
  }
  if(D[1]<-.00001){
    const s=(-1-origin[1])/D[1];
    if(s>.0001&&s<t){t=s;object=3}
  }
  if(object<0)return null;
  const P=add(origin,mul(D,t));
  const N=object===3?[0,1,0]:unit(sub(P,spheres[object][0]));
  const color=object===3?((Math.floor(P[0]*1.55)+Math.floor(P[2]*1.55))&1?[.48,.58,.66]:[.11,.17,.24]):spheres[object][2];
  return {P,N,color,object};
}
const sky=D=>mix([.035,.08,.155],[.51,.74,.95],clamp(D[1]*1.8));
const offset=(P,N)=>add(P,mul(N,.0004));
export function direct(h,L,shadow) {
  const {P,N,color}=h,nl=max(dot(N,L),0);
  if(!nl||shadow&&hit(offset(P,N),L))return [0,0,0];
  return mul(color,1.04*nl);
}
export function trace(O,D,L,depth,shadow) {
  const h=hit(O,D);
  if(!h)return sky(D);
  const {P,N,color,object}=h;
  let c=add(mul(color,.17),direct(h,L,shadow));
  if(depth>0&&object!==3){
    const R=sub(D,mul(N,2*dot(D,N)));
    c=mix(c,trace(offset(P,N),R,L,depth-1,true),object===0?.84:.29);
  }
  return c;
}
export function hemisphere(N,random) {
  const r=sqrt(random()),a=tau*random();
  const X=unit(cross(N,abs(N[0])>.8?[0,1,0]:[1,0,0])),Y=cross(N,X);
  return add(mul(N,sqrt(max(0,1-r*r))),add(mul(X,r*cos(a)),mul(Y,r*sin(a))));
}
export function path(O,D,L,random,remaining=2) {
  const h=hit(O,D);
  if(!h)return sky(D);
  const local=direct(h,L,true);
  if(!remaining)return local;
  const indirect=path(offset(h.P,h.N),hemisphere(h.N,random),L,random,remaining-1);
  return add(local,indirect.map((x,i)=>x*h.color[i]));
}
export function integrate(O,D,steps) {
  let T=1,c=[0,0,0];
  const ds=4/steps;
  for(let i=0;i<steps&&T>.002;i++){
    const [x,y,z]=add(O,mul(D,3+(i+.5)*ds));
    const u=.79*y-.6131*z,v=.6131*y+.79*z;
    const q=sqrt(x*x+u*u)-.83;
    const density=9*Math.exp(-17*(q*q+v*v))+8*Math.exp(-14*(x*x+y*y+z*z));
    const alpha=1-Math.exp(-density*ds);
    const rgb=q<-.46?[1,.57,.09]:[.04+.72*clamp(x+.32),.56+.28*u,.58+.4*v];
    c=add(c,mul(rgb,T*alpha));
    T*=1-alpha;
  }
  return add(c,mul([.011,.032,.068],T));
}
export function rayFrame(W,H,id,t,right,pass=0,sum) {
  const O=[0,.58,5],L=unit([id==='shadow'?sin(t*rad):-.7,.95,id==='shadow'?cos(t*rad):.48]);
  const buf=new Uint8ClampedArray(W*H*4),f=min(H*1.55,W*1.04);
  let state=3353+pass*7243;
  const random=()=>((state=(Math.imul(state,1664525)+1013904223)>>>0)/4294967296);
  for(let y=0;y<H;y++)for(let x=0;x<W;x++){
    const i=x+y*W,D=unit([(x+.5-W/2)/f,(H*.5-y-.5)/f-.128,-1]);
    const c=id==='volume'?integrate(O,D,right?t:6):
      id==='path'?path(O,D,L,random):trace(O,D,L,id==='reflect'&&right?t:0,right||id!=='shadow');
    for(let j=0;j<3;j++){
      const a=sum?(sum[3*i+j]+=c[j])/(pass+1):c[j];
      buf[4*i+j]=255*sqrt(max(0,a));
    }
    buf[4*i+3]=255;
  }
  return buf;
}
