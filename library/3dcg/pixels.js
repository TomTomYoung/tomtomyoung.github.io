import {tau,rad,sin,cos,min,max,abs,sqrt,clamp,dot,add,mul,unit,cross,view,project,vec} from './geometry.js';
import {pot,bary,perspective,backdrop} from './raster.js';
export function pyramid(source,width){
  const levels=[source];
  for(let n=width;n>1;n/=2){
    const next=new Float32Array(n*n/4),a=levels.at(-1);
    for(let y=0;y<n;y+=2)for(let x=0;x<n;x+=2){
      const k=y*n+x;
      next[y*n/4+x/2]=(a[k]+a[k+1]+a[k+n]+a[k+n+1])*.25;
    }
    levels.push(next);
  }
  return levels;
}
let levels;
function initTex(){
  const a=new Float32Array(512**2);
  for(let i=0;i<a.length;i++)a[i]=((i>>3)^(i>>12))&1;
  return pyramid(a,512);
}
export function sample(u,v,lod,linear=true){
  const j=clamp(lod,0,9),a=Math.floor(j),s=j-a;
  const get=l=>{
    const n=512>>l;
    const read=(x,y)=>levels[l][(y&(n-1))*n+(x&(n-1))];
    if(!linear)return read(Math.floor(u*n),Math.floor(v*n));
    const x=u*n-.5,y=v*n-.5,i=Math.floor(x),k=Math.floor(y),fx=x-i,fy=y-k;
    const top=(1-fx)*read(i,k)+fx*read(i+1,k);
    const bottom=(1-fx)*read(i,k+1)+fx*read(i+1,k+1);
    return top*(1-fy)+bottom*fy;
  };
  return (1-s)*get(a)+s*get(min(9,a+1));
}
export function floorLab(ctx,W,H,id,t,right) {
  levels??=initTex();
  backdrop(ctx,W,H,false);
  const im=ctx.getImageData(0,0,W,H),buf=im.data;
  const scale=id==='uv'?t:8,span=id==='uv'?.1875:t/16;
  const a=W*.46,b=a/scale;
  // Two triangles cover a trapezoid. The far edge is "scale" times deeper.
  const A=[W/2-a,H*.92,1,0,0],B=[W/2+a,H*.92,1,1,0];
  const C=[W/2+b,H*.133,1/scale,1,1],D=[W/2-b,H*.133,1/scale,0,1];
  let maxL=0;
  for(const [P,Q,R] of [[A,B,C],[A,C,D]]){
    const uv=(x,y)=>{
      let w=bary(x,y,P,Q,R);
      if(right||id==='mip')w=perspective(w,P,Q,R);
      return [3,4].map(k=>span*(w[0]*P[k]+w[1]*Q[k]+w[2]*R[k]));
    };
    for(let y=0;y<H;y++)for(let x=0;x<W;x++){
      const w=bary(x+.5,y+.5,P,Q,R);
      if(min(...w)<-1e-7)continue;
      const [u,v]=uv(x+.5,y+.5);
      let l=0;
      if(id==='mip'&&right){
        const [u1,v1]=uv(x+1.5,y+.5),[u2,v2]=uv(x+.5,y+1.5);
        const rho=512*max(Math.hypot(u1-u,v1-v),Math.hypot(u2-u,v2-v));
        l=clamp(Math.log2(rho),0,9);maxL=max(maxL,l);
      }
      const val=sample(u,v,l,id==='mip'&&right),k=4*(y*W+x);
      buf[k]=19+224*val;buf[k+1]=106+124*val;buf[k+2]=132+63*val;
    }
  }
  ctx.putImageData(im,0,0);
  if(id==='uv'){
    ctx.strokeStyle='#ff9263';ctx.lineWidth=2;
    ctx.beginPath();ctx.moveTo(A[0],A[1]);ctx.lineTo(C[0],C[1]);ctx.stroke();
  }
  return id==='mip'?'最大 LOD '+maxL.toFixed(1):'奥行き比 1 : '+scale;
}
export function over(front,back,alpha) {
  return front.map((c,i)=>alpha*c+(1-alpha)*back[i]);
}
export function alphaLab(ctx,W,H,t,right){
  backdrop(ctx,W,H,false);
  const im=ctx.getImageData(0,0,W,H),buf=im.data;
  const r=min(W*.243,H*.33),a=t/100;
  let layers=[[.58,[254,146,77]],[.42,[47,215,223]]];
  if(right)layers.reverse();
  for(let y=0;y<H;y++)for(let x=0;x<W;x++){
    let k=4*(x+y*W),color=[buf[k],buf[k+1],buf[k+2]];
    for(const [f,c] of layers)if((x-f*W)**2+(y-H*.5)**2<r*r)color=over(c,color,a);
    buf.set(color,k);
  }
  ctx.putImageData(im,0,0);
  return '合成後 α = '+(1-(1-a)**2).toFixed(2);
}
export function edge(A,B,x,y) {return (B[0]-A[0])*(y-A[1])-(B[1]-A[1])*(x-A[0])}
export function edgeLab(ctx,W,H,t,right){
  backdrop(ctx,W,H,false);
  const k=H/t,n=Math.ceil(W/k),A=[n*.14,t*.85],B=[n*.39,t*.125],C=[n*.86,t*.72];
  let count=0;
  if(right){
    for(let y=0;y<t;y++){
      let a=edge(A,B,.5,y+.5),b=edge(B,C,.5,y+.5),c=edge(C,A,.5,y+.5);
      for(let x=0;x<n;x++){
        if(min(a,b,c)>=0){
          ctx.fillStyle='#3cc6c9';ctx.fillRect(k*x,k*y,k,k);count++;
        }
        a+=A[1]-B[1];b+=B[1]-C[1];c+=C[1]-A[1];
      }
    }
  }
  ctx.strokeStyle='#bde7f233';ctx.lineWidth=1;ctx.beginPath();
  for(let i=0;i<=n;i++){ctx.moveTo(i*k,0);ctx.lineTo(i*k,H)}
  for(let j=0;j<=t;j++){ctx.moveTo(0,j*k);ctx.lineTo(W,j*k)}
  ctx.stroke();
  ctx.beginPath();for(const [x,y] of [A,B,C])ctx.lineTo(x*k,y*k);
  ctx.closePath();ctx.strokeStyle='#ffc16c';ctx.lineWidth=2.5;ctx.stroke();
  return right?count+' 画素':'3 辺';
}
export function covariance(P,T,B,N,W,H) {
  const [x,y,z]=P,d=6-z,f=min(H*.365,W*.232)*6;
  const J=v=>[f*(v[0]+x*v[2]/d)/d,-f*(v[1]+y*v[2]/d)/d];
  let a=.32,b=0,c=.32;
  for(const axis of [T,B,N]){
    const [s,t]=J(axis);a+=s*s;b+=s*t;c+=t*t;
  }
  return [a,b,c];
}
export function splat(ctx,W,H,t,right,yaw){
  backdrop(ctx,W,H);
  const im=ctx.getImageData(0,0,W,H),buf=im.data;
  const list=[],size=t/1000,L=unit([-.52,.7,.58]);
  for(const [p,n,u,v,part] of pot(44).v){
    if(u===1)continue;
    const P=view(p,yaw*rad),N=unit(view(n,yaw*rad));
    const T=unit(cross(N,abs(N[1])>.95?[1,0,0]:[0,1,0])),B=cross(N,T);
    const [sx,sy,q]=project(P,W,H);
    const cov=covariance(P,mul(T,size*1.45),mul(B,size*.7),mul(N,size*.2),W,H);
    const light=.32+.68*max(0,dot(N,L));
    const rgb=(part==='brass'?[255,191,95]:[68,220,234]).map(c=>c*light);
    list.push({sx,sy,q,cov,rgb});
  }
  list.sort((a,b)=>a.q-b.q);
  for(const {sx,sy,cov:[a,b,c],rgb} of list){
    const det=a*c-b*b,r=right?2.9*sqrt(a):1.5,s=right?2.9*sqrt(c):1.5;
    for(let y=max(0,Math.floor(sy-s));y<=min(H-1,sy+s);y++)
    for(let x=max(0,Math.floor(sx-r));x<=min(W-1,sx+r);x++){
      const u=x+.5-sx,v=y+.5-sy;
      const d2=(c*u*u-2*b*u*v+a*v*v)/det;
      const alpha=right?.87*Math.exp(-.5*d2):1;
      if(alpha<.01)continue;
      let k=4*(x+y*W);
      for(let j=0;j<3;j++)buf[k+j]=alpha*rgb[j]+(1-alpha)*buf[k+j];
    }
  }
  ctx.putImageData(im,0,0);
  return list.length.toLocaleString('ja')+(right?' 楕円':' 点');
}
