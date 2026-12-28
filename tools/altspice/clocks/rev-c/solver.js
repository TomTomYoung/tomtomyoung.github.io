// Coordinates: a (driver, +Z), b (escape wheel, -Z), q (verge, -Y), y (weight, down).
// Symmetric drift / velocity solve / drift. Midpoint damping iterated at fixed geometry.
// All physical computations in SI except the detector (mm).
function simulate(pre,opt={},div=1,save=true){
 const m=pre.m,{I,J,D,G,H,k,km,F,ratio:r,drum:R,Ks,Kc,Kg,clear,slip}=m,dt=m.dt/div,h=dt/2;
 const drive=opt.drive??1,mu=opt.mu??m.mu,drag=m.drag*(opt.drag??1),off=opt.off??0;
 const mass=m.mass*drive,wind=m.wind*drive,g=9.80665;
 const floor=opt.floor??m.travel,kf=mass*640000,cf=mass*1440;
 const pairs=detector(pre.rows,m,off),N=Math.round((opt.duration??m.duration)/dt),stride=Math.ceil(N/2300);
 const cg=2*m.zg*Math.sqrt(Kg/(r*r/D+1/J)),cs=mass?2*m.zs*Math.sqrt(Ks/(R*R/D+1/mass)):0;
 let a=0,b=0,q=0,y=0,u=0,w=0,v=0,l=0,time=0,peak=0,deep=0,move=0,lo=0,hi=0,bad='',errMax=0,peakT=0,peakM=0;
 let losses={normal:0,sliding:0,rope:0,mesh:0,bearing:0,ground:0};
 let events=[],frames=[],impact=[],active=0,tLast=0,bucket=0,mult=0;
 let tailLo=0,tailHi=0,bmid=0,tailSpeed=0,tailAngle=0;
 const positive=x=>Math.max(0,x),sum=()=>losses.normal+losses.sliding+losses.rope+losses.mesh+losses.bearing+losses.ground;
 function totals(c){
  let driveEnergy=.5*km*(wind-a)**2,work=mass*g*y+.5*km*wind**2-driveEnergy;
  let kinetic=.5*(I*v*v+J*w*w+D*u*u+mass*l*l),potential=G*(1-Math.cos(q))+.5*k*q*q;
  let shaft=.5*Kg*positive(Math.abs(r*a-b)-clear)**2,cord=mass?.5*Ks*positive(y-R*a)**2:0;
  let groundEnergy=.5*kf*positive(y-floor)**2;
  let E=kinetic+potential+shaft+cord+c+groundEnergy,loss=sum();
  return {E,work,loss,err:E+loss-work,kinetic,potential,shaft,cord,contact:c,groundEnergy,driveEnergy};
 }
 function snapshot(t,peakHit){
  const c=pairs(b,q).reduce((s,d)=>s+.5*Kc*(d.depth*.001)**2,0),z=totals(c);
  errMax=Math.max(errMax,Math.abs(z.err));
  if(save)frames.push({t,a,b,q,y,u,w,v,l,...z,...losses,peakN:peakHit,steps:events.length});
  return z
 }
 if(pairs(0,0).length)bad='初期干渉';
 snapshot(0,0)
 for(let i=1;i<=N&&!bad;i++){
  a+=h*u;b+=h*w;q+=h*v;y+=h*l;
  const e=r*a-b,side=Math.sign(e),mesh=positive(Math.abs(e)-clear),cord=mass?positive(y-R*a):0;
  const push=positive(y-floor);let floorN=0;
  let cc=pairs(b,q),ec=0;
  if(cc.length>1)mult++;
  for(let c of cc){
   const [x,y0,z]=c.p,U=[-y0*.001,x*.001,0],V=[(H+off-z)*.001,0,x*.001];
   const A=dot(U,c.n),B=dot(V,c.n),d=c.depth*.001;
   c.A=A;c.B=B;c.uu=positive(dot(U,U)-A*A);c.vv=positive(dot(V,V)-B*B);c.uv=dot(U,V)-A*B;
   c.K=Kc*d;c.C=2*m.zeta*Math.sqrt(Kc/(A*A/J+B*B/I));ec+=.5*Kc*d*d;
   deep=Math.max(deep,c.depth)
  }
  // Geometry and potential are evaluated at t+dt/2. Resist compression only in a closed gap.
  let U=u,W=w,V=v,L=l,un=u,wn=w,vn=v,ln=l,mg=0,ten=0,ax=0;
  const tq=G*Math.sin(q)+k*q,td=km*(wind-a);
  for(let it=0;it<4;it++){
   mg=mesh?side*positive(Kg*mesh+cg*side*(r*U-W)):0;
   ten=cord?positive(Ks*cord+cs*(L-R*U)):0;
   let tb=mg-m.db*W,tv=-tq-drag*V;
   for(let c of cc){
    let closing=-c.A*W-c.B*V;
    let f=positive(c.K+c.C*closing);
    let tw=c.uu*W+c.uv*V,tv0=c.vv*V+c.uv*W,speed=Math.sqrt(positive(tw*W+tv0*V));
    let fr=mu*f/Math.sqrt(speed*speed+slip*slip);
    tb+=c.A*f-fr*tw;tv+=c.B*f-fr*tv0;
    c.fn=f;c.ln=(f-c.K)*closing;c.lt=fr*speed*speed
   }
   un=u+dt*(td+ten*R-r*mg-m.da*U)/D;
   wn=w+dt*tb/J;
   let vel=v+dt*tv/I;
   ax=Math.sign(vel)*Math.min(Math.abs(vel)*I/dt,F);
   vn=vel-dt*ax/I;
   floorN=push?positive(kf*push+cf*L):0;
   ln=mass?l+dt*(g-(ten+floorN)/mass):0;
   if(it<3){U=(u+un)*.5;W=(w+wn)*.5;V=(v+vn)*.5;L=(l+ln)*.5}
  }
  const t=dt*(i-.5);
  {
   let z=totals(ec);errMax=Math.max(errMax,Math.abs(z.err))
  }
  if(save&&cc.length&&events.length<2&&impact.length<3200){
   const c=cc[0];impact.push({t,forceN:c.fn,depthMm:c.depth,tooth:c.aid,pallet:c.bid})
  }
  for(let c of cc){
   losses.normal+=dt*c.ln;losses.sliding+=dt*c.lt;
   if(c.fn<=0)continue
   const key=c.aid*100+c.bid
   if(key!==active){
    events.push({t,a,b,q,tooth:c.aid,pallet:c.bid,side:c.side,impulse:0,maxN:0,contactTime:0,p:c.p,peakTime:t})
    active=key
   }
   let ev=events.at(-1);ev.impulse+=c.fn*dt;ev.contactTime+=dt;
   if(c.fn>ev.maxN){ev.maxN=c.fn;ev.peakTime=t;ev.p=c.p;ev.peakA=a;ev.peakB=b;ev.peakQ=q;ev.peakY=y;ev.normal=c.n}
   tLast=t;peak=Math.max(peak,c.fn);bucket=Math.max(bucket,c.fn)
  }
  losses.ground+=dt*(floorN-kf*push)*L;
  losses.rope+=dt*(ten-Ks*cord)*(L-R*U)
  losses.mesh+=dt*(mg-side*Kg*mesh)*(r*U-W)
  losses.bearing+=dt*(drag*V*V+ax*V+m.db*W*W+m.da*U*U)
  u=un;w=wn;v=vn;l=ln;
  a+=h*u;b+=h*w;q+=h*v;y+=h*l;time=i*dt;
  peakM=Math.max(peakM,Math.abs(mg));peakT=Math.max(peakT,ten)
  move=Math.max(move,dt*(Math.abs(w)*m.R+Math.abs(v)*m.L))
  hi=Math.max(q,hi);lo=Math.min(q,lo);

  if(i===Math.floor(N*.8)){bmid=b;tailHi=tailLo=q}
  if(i>N*.8){tailLo=Math.min(tailLo,q);tailHi=Math.max(tailHi,q);tailSpeed=Math.max(tailSpeed,Math.abs(v));tailAngle=Math.max(tailAngle,Math.abs(b-bmid))}
  if(!Number.isFinite(a+b+q+y)||Math.abs(w*dt)>.04||move>.2*m.thickness)bad='刻み過大'
  if(deep>.35*m.thickness)bad='接触変形過大'
  if(events.length>10000||b>100)bad='過走'
  if(opt.progress&&i%25000===0)opt.progress(i/N);
  if(i%stride===0||bad||i===N){snapshot(time,bucket);bucket=0}
 }
 const end=totals(pairs(b,q).reduce((s,c)=>s+.5*Kc*(c.depth*.001)**2,0));
 errMax=Math.max(errMax,Math.abs(end.err))
 const count=events.length,order=events.slice(1).every((e,i)=>e.side!==events[i].side&&(e.tooth-events[i].tooth+15)%15===7);
 const mismatch=events.findIndex((e,i)=>i>0&&(e.side===events[i-1].side||(e.tooth-events[i-1].tooth+15)%15!==7));
 const period=order&&count>=6?2*(events.at(-1).t-events[2].t)/(count-3):null;
 const windowT=order&&events.length>=7?(events.at(-1).t-events.at(-7).t)/3:null;
 const errRatio=errMax/(Math.abs(end.work)||1),ok=!bad&&order&&period&&hi>0&&lo<0&&b>1&&events.at(-1).t>=time-.8*period&&tailHi-tailLo>.1&&errRatio<.02;
 const stopped=tailAngle<.005&&tailHi-tailLo<.005&&tailSpeed<.025;
 const state=bad?'数値判定外':errRatio>=.02?'収支要確認':!order?'送り異常':ok?'交互送り':stopped?(count>=6?'途中停止':'始動せず'):'継続未確認'
 const summary={state,firstWrong:mismatch<0?null:events[mismatch].t,firstWrongIndex:mismatch<0?null:mismatch,time,dt,drive,mu,off,count,order,period,windowT,tLast,lo:lo/rad,hi:hi/rad,angle:b/rad,driver:a/rad,drop:y,windLeft:m.n===5?wind-a:null,floor:mass?floor:null,
  peakN:peak,peakT,peakM,maxDepthMm:deep,maxMoveMm:move,mult,tailLo:tailLo/rad,tailHi:tailHi/rad,tailSpeed,tailAngle,
  hairStressPa:m.hair?m.hair.stressPerRad*Math.max(hi,-lo):null,mainStress0Pa:m.main?m.main.stressPerRad*wind:null,
  ...end,...losses,errMax,errRatio,bad}
 return {summary,events,frames,impact}
}
