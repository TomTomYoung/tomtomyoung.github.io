// World: x right, y up. The camera looks along −z after rotating the scene.
export const pi=Math.PI, tau=2*pi, rad=pi/180, {sin,cos,sqrt,max,min,abs,pow}=Math;
export const add=(a,b)=>[a[0]+b[0],a[1]+b[1],a[2]+b[2]];
export const sub=(a,b)=>[a[0]-b[0],a[1]-b[1],a[2]-b[2]];
export const mul=(a,k)=>[a[0]*k,a[1]*k,a[2]*k];
export const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
export const cross=([x,y,z],[u,v,w])=>[y*w-z*v,z*u-x*w,x*v-y*u];
export const unit=a=>mul(a,1/(sqrt(dot(a,a))||1));
export const mix=(a,b,t)=>add(mul(a,1-t),mul(b,t));
export const mean=a=>mul(a.reduce(add,[0,0,0]),1/a.length);
export const clamp=(x,a=0,b=1)=>min(b,max(a,x));
export const vec=(n,fn)=>Array.from({length:n},(_,i)=>fn(i));
export function view([x,y,z],angle=0,pitch=.24) {
  const d=z*cos(angle)-x*sin(angle);
  return [x*cos(angle)+z*sin(angle),y*cos(pitch)-d*sin(pitch),d*cos(pitch)+y*sin(pitch)];
}
export function project([x,y,z],W,H,d=6,parallel=false,zoom=1) {
  const depth=d-z;
  const f=min(H*.365,W*.232)*zoom*(parallel?1:d/depth);
  return [W*.5+f*x,H*.52-f*y,1/depth];
}
export function bezier(p,t) {
  let q=p;
  while(q.length>1) q=q.slice(1).map((b,i)=>mix(q[i],b,t));
  return q[0];
}
export function tilt([x,y,z],amount) {
  const a=-.74*amount;
  return [cos(a)*x-sin(a)*y,sin(a)*x+cos(a)*y,z];
}
// Each vertex stores position, outward normal, u, v, part.
function grid(mesh,nu,nv,surface,part,sign=1) {
  const start=mesh.v.length,h=.0001;
  for(let j=0;j<=nv;j++) for(let i=0;i<=nu;i++){
    const u=i/nu,v=j/nv,p=surface(u,v);
    const du=sub(surface(u+h,v),surface(u-h,v));
    const dv=sub(surface(u,v+h),surface(u,v-h));
    mesh.v.push([p,mul(unit(cross(dv,du)),sign),u,v,part]);
    if(i&&j){
      const k=start+j*(nu+1)+i;
      mesh.f.push([k-nu-2,k-nu-1,k,k-1]);
    }
  }
}
export function profile(belly=1.36) {
  return [[.53,-.76,0],[belly,-.55,0],[belly,.24,0],[.62,.54,0]];
}
export function revolve([r,y],u) {return [r*cos(tau*u),y,r*sin(tau*u)]}
export function teapot(n=36,belly=1.36,polygon=false) {
  let m={v:[],f:[]};
  const lathe=(points,j,part,sgn=1,angular=n)=>{
    const curve=t=>{
      if(!polygon||part!=='body')return bezier(points,t);
      const k=clamp(Math.floor(t*3),0,2);
      return mix(points[k],points[k+1],t*3-k);
    };
    grid(m,angular,j,(u,v)=>revolve(curve(v),u),part,sgn);
  };
  const k=max(3,Math.round(n/4)),r=max(6,Math.round(n/3));
  lathe(profile(belly),polygon?3:2*k,'body');
  lathe([[.005,-.84,0],[.62,-.85,0],[.6,-.84,0],[.53,-.76,0]],4,'brass');
  lathe([[.62,.54,0],[.77,.54,0],[.72,.63,0],[.62,.63,0]],4,'brass');
  lathe([[.62,.63,0],[.54,.8,0],[.25,.83,0],[.001,.83,0]],k,'lid');
  lathe([[.13,.8,0],[.04,.94,0],[.3,1.065,0],[.001,1.07,0]],k,'brass',1,r*2);
  // Sweep circular sections in the plane perpendicular to the centreline.
  function sweep(path,radius,j,part) {
    const surf=(u,t)=>{
      const p=bezier(path,t),d=unit(sub(bezier(path,t+.001),bezier(path,t-.001)));
      const a=cos(u*tau)*radius(t);
      return [p[0]+d[1]*a,p[1]-d[0]*a,sin(tau*u)*radius(t)];
    };
    grid(m,r,j,surf,part);
    return surf;
  }
  sweep([[-.78,.26,0],[-2.09,1,0],[-1.84,-.48,0],[-.82,-.51,0]],t=>.093+.035*cos(pi*t)**4,2*k+3,'handle');
  const path=[[.78,-.31,0],[1.46,-.36,0],[1.19,.44,0],[1.84,.64,0]];
  const radius=t=>.285-.23*t+.079*t**5;
  const outer=sweep(path,radius,2*k,'spout');
  const end=path[3];
  grid(m,r,2,(u,t)=>mix(outer(u,1),end,t*.27),'brass');
  grid(m,r,4,(u,v)=>mix(outer(u,.76+.24*v),bezier(path,.76+.24*v),.27),'inside',-1);
  grid(m,r,1,(u,v)=>mix(outer(u,.76),bezier(path,.76),.27+v*.729),'inside');
  return m;
}
// Closed quad mesh of a wheel. No boundary or crease rules are needed.
export function wheel(sides=8) {
  const p=[],f=[];
  const ring=[[.54,-.33],[1.16,-.33],[1.16,.33],[.54,.33]];
  for(let i=0;i<sides;i++) for(let j=0;j<4;j++){
    const [r,z]=ring[j],a=i*tau/sides,b=(i+1)%sides,h=(j+1)%4;
    p.push([r*cos(a),r*sin(a),z]);f.push([i*4+j,b*4+j,b*4+h,i*4+h]);
  }
  return {p,f};
}
export function subdivide({p,f}) {
  const F=f.map(face=>mean(face.map(i=>p[i])));
  const E=new Map(), faces=p.map(()=>[]), mid=p.map(()=>[]);
  const key=(a,b)=>min(a,b)+':'+max(a,b);
  f.forEach((face,i)=>face.forEach((a,k)=>{
    const b=face[(k+1)%face.length],id=key(a,b);
    if(!E.has(id))E.set(id,{a,b,adj:[]});
    E.get(id).adj.push(F[i]);
    faces[a].push(F[i]);mid[a].push(mix(p[a],p[b],.5));
  }));
  const q=p.map((P,i)=>{
    const n=faces[i].length;
    return mul(add(add(mean(faces[i]),mul(mean(mid[i]),2)),mul(P,n-3)),1/n);
  });
  for(const e of E.values()){
    e.index=q.length;q.push(mean([p[e.a],p[e.b],...e.adj]));
  }
  const out=[];
  f.forEach((face,i)=>{
    const center=q.push(F[i])-1;
    face.forEach((a,k)=>{
      const b=face[(k+1)%face.length],c=face[(k+face.length-1)%face.length];
      out.push([a,E.get(key(a,b)).index,center,E.get(key(c,a)).index]);
    });
  });
  return {p:q,f:out};
}
export function torus() {
  const p=[], f=[], M=18,N=10;
  for(let i=0;i<M;i++)for(let j=0;j<N;j++){
    const u=i*tau/M,v=j*tau/N,a=.81+.34*cos(v);
    p.push([a*cos(u),a*sin(u),.34*sin(v)]);
    const A=i*N+j,B=(i+1)%M*N+j,C=(i+1)%M*N+(j+1)%N,D=i*N+(j+1)%N;
    f.push([A,B,C],[A,C,D]);
  }
  return {p,f};
}
function faceNormal(p,[a,b,c]) {return unit(cross(sub(p[b],p[a]),sub(p[c],p[a])))}
export function asMesh({p,f}) {
  const ns=p.map(()=>[0,0,0]);
  for(const face of f){
    const n=faceNormal(p,face);
    for(const i of face)ns[i]=add(ns[i],n);
  }
  return {v:p.map((v,i)=>[v,unit(ns[i]),0,0,'wheel']),f};
}
// Q is the sum of outer products of unit plane equations.
export function quadrics(p,f) {
  const Q=p.map(()=>new Float64Array(16));
  for(const face of f){
    const N=faceNormal(p,face),a=[...N,-dot(N,p[face[0]])];
    for(const i of face) for(let k=0;k<16;k++) Q[i][k]+=a[k>>2]*a[k%4];
  }
  return Q;
}
export function qcost(q,v){
  const a=[...v,1];let e=0;
  for(let k=0;k<16;k++) e+=q[k]*a[k>>2]*a[k%4];
  return e;
}
export function simplify({p,f},goal) {
  const Q=quadrics(p,f);p=p.slice();let last=0;
  while(f.length>goal){
    const adj=p.map(()=>new Set()),edges=[];
    for(const face of f)for(let i=0;i<3;i++){
      const a=face[i],b=face[(i+1)%3];
      adj[a].add(b);adj[b].add(a);
      if(a<b)edges.push([a,b]);
    }
    let best=Infinity,choice;
    for(const [a,b] of edges){
      const v=mix(p[a],p[b],.5),cost=qcost(Q[a],v)+qcost(Q[b],v);
      if(cost>=best)continue;
      if([...adj[a]].filter(i=>adj[b].has(i)).length!==2)continue;
      best=cost;choice=[a,b,v];
    }
    if(!choice)break;
    const [a,b,v]=choice; p[a]=v;last=best;
    for(let k=0;k<16;k++)Q[a][k]+=Q[b][k];
    f=f.map(t=>t.map(i=>i===b?a:i)).filter(t=>new Set(t).size===3);
  }
  const used=[...new Set(f.flat())],id=new Map(used.map((x,i)=>[x,i]));
  return {p:used.map(i=>p[i]),f:f.map(t=>t.map(i=>id.get(i))),last};
}
