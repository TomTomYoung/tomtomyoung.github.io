// Right, down and forward axes in world coordinates. Pixel centres are (x+.5,y+.5).
export const F=Float32Array, {abs,sqrt,cos,sin,exp,log,max,min,floor}=Math;
export const clip=(x,a=0,b=1)=>max(a,min(b,x));
export const add=(a,b)=>a.map((v,i)=>v+b[i]),sub=(a,b)=>a.map((v,i)=>v-b[i]);
export const mul=(a,t)=>a.map(x=>x*t),dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
export const norm=x=>sqrt(dot(x,x)),unit=a=>mul(a,1/(norm(a)||1));
export const cross=([x,y,z],[a,b,c])=>[y*c-z*b,z*a-x*c,x*b-y*a];
export const sig=x=>1/(1+exp(-x)),logit=x=>log(x/(1-x));
export const BG=[.065,.135,.205],rad=Math.PI/180;
export const random=seed=>()=>((seed=(Math.imul(1664525,seed)+1013904223)>>>0)/4294967296);
export function orbit(angle,elev,fov){
  const t=angle*rad,h=elev*rad;
  const o=[3*sin(t)*cos(h),3*sin(h),3*cos(t)*cos(h)];
  const f=unit(mul(o,-1)),r=[cos(t),0,-sin(t)],d=cross(f,r);
  return {o,r,d,f,fx:.5/Math.tan(.5*fov*rad),fy:.5/Math.tan(.5*fov*rad),cx:.5,cy:.5};
}
export function ray(c,u,v){
  const x=(u-c.cx)/c.fx,y=(v-c.cy)/c.fy;
  return unit([0,1,2].map(i=>c.r[i]*x+c.d[i]*y+c.f[i]));
}
export function project(c,p){
  const q=sub(p,c.o),z=dot(q,c.f);
  return [c.cx+c.fx*dot(q,c.r)/z,c.cy+c.fy*dot(q,c.d)/z,z];
}
export function blendCam(cams,pos){
  const a=cams[floor(pos)],b=cams[min(floor(pos)+1,cams.length-1)],t=pos%1;
  if(!t)return a;
  const lerp=(u,v)=>u*(1-t)+v*t;
  const blend=k=>a[k].map((x,i)=>lerp(x,b[k][i]));
  const f=unit(blend('f')),r=unit(cross(blend('d'),f)),d=cross(f,r);
  const o=mul(unit(blend('o')),lerp(norm(a.o),norm(b.o)));
  return {o,f,r,d,fx:lerp(a.fx,b.fx),fy:lerp(a.fy,b.fy),cx:lerp(a.cx,b.cx),cy:lerp(a.cy,b.cy)};
}
// Least squares closest point to the training optical axes: Σ(I−ffᵀ) c = Σ(I−ffᵀ) o.
export function normalize(cams,hold){
  const train=cams.filter((_,i)=>i!==hold);
  const M=Array.from({length:3},()=>[0,0,0,0]);
  for(const {o,f} of train)for(let i=0;i<3;i++)for(let j=0;j<3;j++){
    const w=+(i===j)-f[i]*f[j];M[i][j]+=w;M[i][3]+=w*o[j];
  }
  for(let i=0;i<3;i++){
    let l=i;for(let k=i+1;k<3;k++)if(abs(M[k][i])>abs(M[l][i]))l=k;
    [M[l],M[i]]=[M[i],M[l]];
    const scale=M[i][i];
    if(abs(scale)<1e-5)throw Error('向きが平行なため中心を求められません。被写体を囲む視点を選んでください。');
    M[i]=M[i].map(v=>v/scale);
    for(let k=0;k<3;k++)if(k!==i)M[k]=M[k].map((v,j)=>v-M[k][i]*M[i][j]);
  }
  const center=M.map(row=>row[3]),dist=train.map(c=>norm(sub(c.o,center))).sort((a,b)=>a-b);
  const radius=dist[floor(dist.length/2)];
  if(!(radius>1e-7)||train.filter(c=>dot(c.f,sub(center,c.o))>0).length<train.length*.7)
    throw Error('カメラが共通の対象に向いていません。座標系と撮影位置を確認してください。');
  return cams.map(c=>({...c,o:mul(sub(c.o,center),3/radius)}));
}
export function metric(rgb,target){
  let s=0;for(let i=0;i<rgb.length;i++)s+=(rgb[i]-target[i])**2;
  const mse=s/rgb.length;
  if(!Number.isFinite(mse))throw Error('計算が不安定になりました。カメラ設定を確認してください。');
  return {mse,psnr:-10*Math.log10(max(mse,1e-12))};
}
export function adam(w,g,m,v,i,rate,correction){
  const x=g[i];
  m[i]=.9*m[i]+.1*x;v[i]=.999*v[i]+.001*x*x;
  w[i]-=rate*correction*m[i]/(sqrt(v[i])+1e-8);g[i]=0;
}
export const bias=t=>sqrt(1-.999**t)/(1-.9**t);
export const training=data=>data.cams.map((cam,i)=>({cam,pixels:data.images[i]})).filter((_,i)=>i!==data.hold);
export function bytes(a){
  const b=new Uint8ClampedArray(a.length/3*4);
  for(let i=0,k=0;i<a.length;i+=3,k+=4){
    b[k]=a[i]*255;b[k+1]=a[i+1]*255;b[k+2]=a[i+2]*255;b[k+3]=255;
  }return b;
}
