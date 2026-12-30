import {pi,tau,rad,sin,cos,sqrt,max,min,abs,pow,add,sub,mul,unit,clamp,dot,mix,cross,view,project,teapot,tilt,wheel,subdivide,torus,simplify,asMesh} from './geometry.js';

export function backdrop(ctx,W,H,shadow=true) {
  const g=ctx.createRadialGradient(W*.52,H*.44,0,W*.5,H*.5,W*.69);
  g.addColorStop(0,'#26445a');g.addColorStop(.6,'#12283e');g.addColorStop(1,'#09192d');
  ctx.fillStyle=g;ctx.fillRect(0,0,W,H);
  ctx.lineWidth=1;
  for(let i=-26;i<=26;i++){
    ctx.strokeStyle='rgba(150,210,242,.12)';
    ctx.beginPath();ctx.moveTo(W/2+i*H*.069,H*.68);ctx.lineTo(W/2+i*H*.21,H);ctx.stroke();
  }
  for(let i=0;i<=9;i++){
    ctx.beginPath();ctx.moveTo(0,H*(.68+.014*i+.0023*i*i));ctx.lineTo(W,H*(.68+.014*i+.0023*i*i));ctx.stroke();
  }
  if(shadow){
    ctx.save();ctx.translate(W*.5,H*.838);ctx.scale(1,.19);
    let r=min(H*.56,W*.36),s=ctx.createRadialGradient(0,0,0,0,0,r);
    s.addColorStop(0,'#030918ed');s.addColorStop(1,'#03091800');
    ctx.fillStyle=s;ctx.fillRect(-r,-r,r*2,r*2);ctx.restore();
  }
}
export function phong(N,L,V,s) {
  const nl=max(0,dot(N,L));
  const R=sub(mul(N,2*nl),L);
  const spec=nl>0?pow(max(0,dot(R,V)),s):0;
  return [.06+.035*nl+.94*spec,.23+.48*nl+.75*spec,.27+.52*nl+.72*spec];
}
export function microfacet(N,L,V,r) {
  const H=unit(add(L,V)),nh=max(0,dot(N,H));
  const nl=max(0,dot(N,L)), nv=max(.0001,dot(N,V)),vh=clamp(dot(V,H));
  const a=r*r,a2=a*a;
  const D=a2/(pi*(nh*nh*(a2-1)+1)**2);
  const g=t=>2*t/(t+sqrt(a2+(1-a2)*t*t));
  const G=g(nv)*g(nl),F=.04+.96*(1-vh)**5;
  const spec=D*G*F/max(.000001,4*nl*nv);
  return [.032,.39,.46].map(c=>.15*c+4.6*nl*((1-F)*c/pi+spec));
}
export function enamel(N,L,V,u,v,part) {
  if(part==='inside')return [.01,.02,.024];
  const [x,y,z]=N, nl=max(0,dot(N,L)),nv=clamp(dot(N,V));
  const R=sub(mul(N,2*nv),V),H=unit(add(V,L));
  let base=[.009,.34,.41];
  if(part==='body'){
    const edge=abs(v-.54),pattern=.044*cos(u*16*tau);
    if(abs(edge-.1)<.009||abs(edge-.121)<.004||
        abs(abs(v-.54-pattern)-.021)<.007||abs(v-.54+.046*cos(u*16*tau))<.009)base=[.87,.82,.51];
    if(v>.905||v<.064)base=[.012,.18,.23];
  }
  const gold=part==='brass'||(part==='spout'&&v>.943);
  if(gold)base=[.92,.44,.091];
  const diffuse=.12+.15*y+.79*nl;
  const rim=pow(1-nv,3);
  const shine=pow(max(0,dot(N,H)),95)*.86;
  const window=(dir,w,h)=>max(0,1-((R[0]-dir)/w)**8-((R[1]-.36)/h)**8)*(R[2]>.05);
  const studio=.57*window(-.56,.15,.39)+.53*window(-.32,.061,.39)+.13*window(.78,.095,.46);
  const gloss=rim*(.19+.47*max(0,y))+.062*max(0,R[1])+shine+studio;
  return base.map((c,k)=>c*max(.05,diffuse)+gloss*(gold?[1,.79,.38][k]:[.76,.94,1][k]));
}
export function bump(N,u,v,height){
  const a=u*18*tau,b=v*8*tau;
  const T=unit(cross(N,[0,1,0])),B=cross(T,N);
  const du=cos(a)*sin(b)*height,dv=sin(a)*cos(b)*height;
  return unit(sub(N,add(mul(T,du),mul(B,dv))));
}
export function bary(x,y,A,B,C) {
  const det=(B[1]-C[1])*(A[0]-C[0])+(C[0]-B[0])*(A[1]-C[1]);
  const a=((B[1]-C[1])*(x-C[0])+(C[0]-B[0])*(y-C[1]))/det;
  const b=((C[1]-A[1])*(x-C[0])+(A[0]-C[0])*(y-C[1]))/det;
  return [a,b,1-a-b];
}
export function perspective([a,b,c],A,B,C) {
  const q=a*A[2]+b*B[2]+c*C[2];
  return [a*A[2]/q,b*B[2]/q,c*C[2]/q,q];
}
export function raster(ctx,W,H,model,opt) {
  const {mode,angle,L,power,amount,depth=true,parallel=false,pitch=.24,d=6,zoom=1}=opt;
  const im=ctx.getImageData(0,0,W,H),buf=im.data,Z=new Float32Array(W*H);
  const eye=[0,0,d];
  const verts=model.v.map(([p,n,u,v,part])=>{
    const pos=view(tilt(p,amount||0),angle,pitch);
    const N=view(tilt(n,amount||0),angle,pitch);
    const s=project(pos,W,H,d,parallel,zoom);
    const V=unit(sub(eye,pos));
    return {pos,N,u,v,part,s,V,col:phong(N,L,V,power)};
  });
  let tested=0,passed=0;
  const stamp=(k,c)=>{
    buf[4*k]=255*sqrt(max(0,c[0]));buf[4*k+1]=255*sqrt(max(0,c[1]));buf[4*k+2]=255*sqrt(max(0,c[2]));
  };
  function triangle(I,J,K){
    const A=I.s,B=J.s,C=K.s;
    const x0=max(0,Math.floor(min(A[0],B[0],C[0]))),x1=min(W-1,Math.ceil(max(A[0],B[0],C[0])));
    const y0=max(0,Math.floor(min(A[1],B[1],C[1]))),y1=min(H-1,Math.ceil(max(A[1],B[1],C[1])));
    if(abs((A[0]-C[0])*(B[1]-C[1])-(B[0]-C[0])*(A[1]-C[1]))<1e-7)return;
    let flat;
    if(mode==='flat'){
      let N=unit(cross(sub(K.pos,I.pos),sub(J.pos,I.pos)));
      if(dot(N,I.N)<0)N=mul(N,-1);
      flat=phong(N,L,I.V,power);
    }
    for(let y=y0;y<=y1;y++) for(let x=x0;x<=x1;x++){
      const w=bary(x+.5,y+.5,A,B,C);
      if(w[0]<-1e-7||w[1]<-1e-7||w[2]<-1e-7) continue;
      const [a,b,c,q]=perspective(w,A,B,C),k=x+y*W;
      tested++;
      if(depth&&q<Z[k])continue;
      Z[k]=q;passed++;
      if(mode==='wire')continue;
      if(flat){stamp(k,flat);continue}
      const interp=(r,s,t)=>[a*r[0]+b*s[0]+c*t[0],a*r[1]+b*s[1]+c*t[1],a*r[2]+b*s[2]+c*t[2]];
      if(mode==='gouraud'){stamp(k,interp(I.col,J.col,K.col));continue}
      const u=a*I.u+b*J.u+c*K.u,v=a*I.v+b*J.v+c*K.v;
      let N=unit(interp(I.N,J.N,K.N));
      const V=unit(sub(eye,interp(I.pos,J.pos,K.pos)));
      if(mode==='bump'&&I.part==='body')N=bump(N,u,v,opt.height);
      const col=mode==='enamel'?enamel(N,L,V,u,v,I.part):
        mode==='pbr'?microfacet(N,L,V,opt.rough):phong(N,L,V,power);
      stamp(k,col);
    }
  }
  for(const face of model.f) for(let j=2;j<face.length;j++)
    triangle(verts[face[0]],verts[face[j-1]],verts[face[j]]);
  ctx.putImageData(im,0,0);
  if(mode==='wire'||opt.edges){
    ctx.lineJoin='round';ctx.lineWidth=max(.85,H/435);
    const draw=(hidden)=>{
      ctx.beginPath();ctx.strokeStyle=hidden?'#71d6ed24':mode==='wire'?'#81edffdc':'#0826389c';
      for(const face of model.f)for(let i=0;i<face.length;i++){
        let A=verts[face[i]].s,B=verts[face[(i+1)%face.length]].s;
        const x=Math.floor((A[0]+B[0])/2),y=Math.floor((A[1]+B[1])/2);
        if(!hidden&&(A[2]+B[2])/2<Z[y*W+x]-.001)continue;
        ctx.moveTo(A[0],A[1]);ctx.lineTo(B[0],B[1]);
      }
      ctx.stroke();
    };
    if(mode==='wire')draw(true);
    draw(false);
  }
  return {tested,passed,verts:model.v.length,faces:model.f.length,tris:model.f.reduce((a,f)=>a+f.length-2,0)};
}
const pots=new Map(),cuts=new Map();
export function pot(n) {
  if(!pots.has(n))pots.set(n,teapot(n));
  return pots.get(n);
}
export function objectLab(ctx,W,H,id,t,right,yaw) {
  let m=pot(40),o={angle:yaw*rad,L:unit([-.6,.78,.79]),mode:'enamel',power:44};
  let desc='';
  switch(id){
    case 'intro':
      if(!right){m=pot(24);o.mode='wire'}
      o.L=unit([sin(t*rad),.78,cos(t*rad)]);break;
    case 'projection':
      m=pot(20);o.d=t;o.parallel=!right;o.mode='wire';o.zoom=.91;break;
    case 'curve':
      m=teapot(32,t,!right);o.mode=right?'phong':'flat';o.zoom=.9;break;
    case 'gouraud':
      m=pot(t);o.mode=right?'gouraud':'flat';o.power=12;break;
    case 'motion':
      o.amount=right?t/100:Math.round(t/100);o.zoom=.79;
      desc=(o.amount*.74/rad).toFixed(1)+'°';break;
    case 'depth':
      m=pot(26);o.angle+=t*rad;o.depth=right;break;
    case 'phong':
      m=pot(12);o.L=unit([.65,.82,.72]);o.mode=right?'phong':'gouraud';o.power=t;break;
    case 'subdivision':{
      let cage=wheel();if(right)for(let i=0;i<t;i++)cage=subdivide(cage);
      m=asMesh(cage);o.mode='flat';o.edges=true;o.pitch=.38;break;
    }
    case 'bump':
      o.mode=right?'bump':'phong';o.height=t/100;break;
    case 'qem':{
      if(!cuts.has(t))cuts.set(t,simplify(torus(),t));
      const cut=right?cuts.get(t):torus();
      m=asMesh(cut);o.mode='flat';o.edges=true;o.pitch=.45;
      desc=cut.f.length+' 三角形';break;
    }
    case 'ggx':
      o.L=unit([.04,.88,1.1]);o.mode='pbr';o.rough=right?t/100:.16;desc='α = '+(o.rough**2).toFixed(3);break;
  }
  backdrop(ctx,W,H,id!=='motion'&&id!=='subdivision'&&id!=='qem');
  const r=raster(ctx,W,H,m,o);
  if(id==='depth')desc=(r.tested-r.passed).toLocaleString('ja')+' 回棄却';
  return desc||r.tris.toLocaleString('ja')+' 三角形';
}
