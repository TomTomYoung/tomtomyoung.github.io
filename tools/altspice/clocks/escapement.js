// Native triangle mesh -> convex prism features. SI torque & energy; AltSpice lengths in mm.
// Two independent generalized coordinates b (wheel about -Z), q (verge about -Y).
'use strict'
const Pi=Math.PI,rad=Pi/180
function sub(a,b){return [a[0]-b[0],a[1]-b[1],a[2]-b[2]]}
function mul(a,k){return [a[0]*k,a[1]*k,a[2]*k]}
function dot(a,b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]}
function cross(a,b){return [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]}
function unit(a){let m=Math.sqrt(dot(a,a));return m>1e-8?mul(a,1/m):null}
function uniq(ds,n){if(n&&!ds.some(d=>Math.abs(dot(n,d))>1-2e-9))ds.push(n)}
function hull({p,g}){
 let f=g.attributes.position.array,V=[],normals=[],edges=new Map
 for(let j=0;j<f.length;j+=9){
  const vs=[]
  for(let i=j;i<j+9;i+=3){
   let k=V.findIndex(v=>Math.abs(v[0]-f[i])+Math.abs(v[1]-f[i+1])+Math.abs(v[2]-f[i+2])<1e-6)
   if(k<0)k=V.push([f[i],f[i+1],f[i+2]])-1
   vs.push(k)
  }
  let [a,b,c]=vs.map(i=>V[i]),n=unit(cross(sub(b,a),sub(c,a)))
  if(!n)continue
  if(V.some(v=>dot(n,sub(v,a))>1e-4))throw Error('凸形状が必要です。'+p.name)
  uniq(normals,n)
  for(let i=0;i<3;i++){
   let u=vs[i],v=vs[(i+1)%3],k=Math.min(u,v)*1000+Math.max(u,v),e=edges.get(k)
   if(!e)edges.set(k,{u,v,n})
   else if(Math.abs(dot(e.n,n))<.99999999)e.ridge=true
  }
 }
 const dir=[]
 for(let {u,v,ridge}of edges.values())if(ridge)uniq(dir,unit(sub(V[u],V[v])))
 let O=V.reduce((a,v)=>a.map((t,i)=>t+v[i]/V.length),[0,0,0])
 let radius=Math.max(...V.map(v=>Math.sqrt(dot(sub(v,O),sub(v,O)))))
 let a=[...V,...normals,...dir],out=a.map(v=>[...v])
 return {id:p.id,name:p.name,orig:a,out,nv:V.length,O,radius,vertices:out.slice(0,V.length),normals:out.slice(V.length,V.length+normals.length),edges:out.slice(V.length+normals.length)}
}
function rotate(o,c,s,H,off){ // H null for wheel
 for(let i=0;i<o.orig.length;i++){
  let a=o.orig[i],p=o.out[i]
  if(H===null){p[0]=c*a[0]+s*a[1];p[1]=c*a[1]-s*a[0]}
  else {let k=i<o.nv?H:0;p[0]=c*a[0]-s*(a[2]-k);p[2]=s*a[0]+c*(a[2]-k)+k+(i<o.nv?off:0)}
 }
}
function contact(A,B){
 let gap=-Infinity,n
 const v=A.vertices,w=B.vertices
 function sep(d){
  let lo=Infinity,hi=-Infinity,m=Infinity,M=-Infinity
  for(let p of v){let x=dot(p,d);if(x<lo)lo=x;if(x>hi)hi=x}
  for(let p of w){let x=dot(p,d);if(x<m)m=x;if(x>M)M=x}
  if(m>=hi||lo>=M)return true
  if(m-hi>gap){gap=m-hi;n=d}
  if(lo-M>gap){gap=lo-M;n=mul(d,-1)}
  return false
 }
 for(let k of B.normals)if(sep(k))return
 for(let k of A.normals)if(sep(k))return
 for(let i of A.edges)for(let j of B.edges){let k=unit(cross(i,j));if(k&&sep(k))return}
 let dA=-Infinity,dB=Infinity
 for(let p of v)dA=Math.max(dA,dot(p,n))
 for(let p of w)dB=Math.min(dB,dot(p,n))
 let u=v.filter(p=>dot(p,n)>dA-1e-6),z=w.filter(p=>dot(p,n)<dB+1e-6)
 let a=u[0]
 if(z.length===1)a=sub(z[0],mul(n,gap))
 else if(u.length===2&&z.length===2){
  let e=sub(u[1],u[0]),h=sub(z[1],z[0]),l=dot(n,cross(e,h))
  if(Math.abs(l)>1e-9)a=sub(u[0],mul(e,-Math.min(1,Math.max(0,dot(n,cross(sub(z[0],u[0]),h))/l))))
 }else if(u.length>1){
  // Parallel support features. Clip the incident edge against the opposite polyhedron.
  let [aa,bb,Y]=u.length<=z.length?[u,z,B]:[z,u,A],ax=Y===B?n:mul(n,-1)
  let end=aa[1],p=sub(aa[0],mul(ax,-gap)),e=sub(end,aa[0]),l=0,r=1
  for(let k of Y.normals){
   let h=dot(k,e)
   if(Math.abs(h)<1e-9)continue
   let l0=Infinity,h0=-Infinity
   for(let x of Y.vertices){let d=(dot(k,x)-dot(k,p))/h;l0=Math.min(l0,d);h0=Math.max(h0,d)}
   l=Math.max(l,l0);r=Math.min(r,h0)
  }
  a=sub(aa[0],mul(e,-(l+r)/2));if(Y===A)a=sub(a,mul(n,gap))
 }
 return {n,p:sub(a,mul(n,-gap/2)),depth:-gap,aid:A.id,bid:B.id}
}
function detector(rows,model,off=0){
 let teeth=rows.filter(r=>model.teeth.includes(r.p.id)).map(hull),pals=rows.filter(r=>model.pals.includes(r.p.id)).map(hull)
 const H=model.H
 if(!teeth.length||pals.length!==2)throw Error('歯・爪を確認してください')
 return function pairs(b,q){
  let cb=Math.cos(b),sb=Math.sin(b),cq=Math.cos(q),sq=Math.sin(q),hits=[]
  for(let B of pals){
   let x=cq*B.O[0]-sq*(B.O[2]-H),y=B.O[1],z=sq*B.O[0]+cq*(B.O[2]-H)+H+off,ready=false
   for(let A of teeth){
    let W=A.O,dx=cb*W[0]+sb*W[1]-x,dy=cb*W[1]-sb*W[0]-y,dz=W[2]-z
    if(dx*dx+dy*dy+dz*dz>(A.radius+B.radius)**2)continue
    if(!ready){rotate(B,cq,sq,H,off);ready=true}
    rotate(A,cb,sb,null,0)
    let h=contact(A,B)
    if(h){h.side=B.O[1]>0?1:-1;hits.push(h)}
   }
  }
  return hits
 }
}
// Relative velocity at the common contact point is W*b' + V*q' (pallet minus tooth).
// Inelastic normal impulse followed by a Coulomb-limited tangential impulse
// in the one remaining slip direction. No prescribed pallet order, impulses or release angle.
function compute(rows,m,opt={},div=1,detail=false){
 let {I,J,drag,k,gravity,H,dt,duration}=m
 dt/=div
 const off=opt.off||0,mu=opt.mu??m.mu,T=opt.T??m.T,F=opt.F??m.F
 if(opt.I)I=opt.I
 const pairs=detector(rows,m,off)
 let q=(opt.q??m.q)*rad,b=(opt.b??m.b)*rad,v=0,w=0
 const start=pairs(b,q),b0=b,initial=q,energy=()=>.5*(J*w*w+I*v*v)+gravity*(1-Math.cos(q))+k*q*q/2
 let active=new Map, E0=energy(),loss=0,maxErr=0,maxDepth=0,peakIter=0,maxIterDepth=0,maxMove=0,peakq=q,lowq=q,ret=0,far=b,last=0,reversal=0,oldDirection=0,miss=0
 let records=[],events=[],frames=[],log=[],failure='',imp=0,acc=0,hit=null,first=null,prevHit=0,seq=[],times=[],angles=[],counts=[0,0],lastAny=0,totalLoss=0,contactLoss=0,frictionLoss=0
 const N=Math.round(duration/dt),stride=Math.max(1,Math.round(N/(m.samples||1600)))
 if(start.length)failure='初期干渉'
 function frame(t,h){
  let d={t,b,q,w,v,side:h?.side||0,tooth:h?.aid||0,pallet:h?.bid||0,p:h?.p||null,steps:events.length,imp,work:T*(b-b0),E:energy(),loss}
  frames.push(d);hit=null;imp=0
 }
 frame(0,start[0])
 let t=0,since=0,minQ=q,maxQ=q
 for(let i=1;i<=N&&!failure;i++){
  t=i*dt
  let a0=q,bx=b,va=v,wa=w
  const a=x=>-(gravity*Math.sin(x)+k*x)/I
  const kick=(x,y)=>{
   let f=y+a(x)*dt/2,amount=Math.min(Math.abs(f),(.5*dt/I)*(F+drag*Math.abs(f)))
   let after=f-Math.sign(f)*amount
   loss+=I*.5*(f*f-after*after);return after
  }
  v=kick(q,v);w+=.5*dt*T/J;q+=dt*v;b+=dt*w
  v=kick(q,v);w+=.5*dt*T/J
  maxMove=Math.max(maxMove,Math.abs(b-bx)*m.R+Math.abs(q-a0)*m.L)
  let cs=pairs(b,q),iter=0
  while(cs.length&&iter<14){
   let changed=false
   for(let h of cs){
    if(h.depth<1e-12*m.R)continue
    changed=true
    maxDepth=Math.max(maxDepth,h.depth)
    let [x,y,z]=h.p,U=[-y*.001,x*.001,0],V=[(H+off-z)*.001,0,x*.001]
    let A=dot(U,h.n),B=dot(V,h.n),den=A*A/J+B*B/I
    if(den<1e-16){failure='拘束特異点';break}
    let correction=(h.depth+2e-13*m.R)*.001/den
    b+=A/J*correction;q+=B/I*correction
    let vn=A*w+B*v
    if(vn>=0)continue
    let j=-vn/den,wn=w+A/J*j,ve=v+B/I*j
    let tangent=unit(sub(mul(U,wn),mul(V,-ve))),jn=j,jt=0
    let E1=.5*(J*w*w+I*v*v),En=.5*(J*wn*wn+I*ve*ve)
    if(tangent&&mu>0){
     let C=dot(U,tangent),D=dot(V,tangent),crossTerm=A*C/J+B*D/I,slip=C*wn+D*ve
     let mtt=C*C/J+D*D/I-crossTerm**2/den
     if(mtt>1e-14){
      let limit=1-mu*crossTerm/den
      jt=Math.min(slip/mtt,limit>0?mu*j/limit:Infinity)
      jn=j+crossTerm*jt/den
      wn=w+(A*jn-C*jt)/J;ve=v+(B*jn-D*jt)/I
     }
    }
    let E2=.5*(J*wn*wn+I*ve*ve)
    // A persistent constraint has no normal work. Integrate sliding loss with
    // the pre/post midpoint velocity. Count kinetic loss only on impact.
    let key=h.aid*1000+h.bid,continuous=active.get(key)===i-1
    let Ln=continuous?0:E1-En,Lt=continuous?(jt&&tangent?jt*(dot(U,tangent)*(wa+wn)+dot(V,tangent)*(va+ve))/2:0):En-E2
    if(continuous&&Math.abs(A*wa+B*va)>Math.abs(vn)*.25){Ln=E1-En;Lt=En-E2}
    w=wn;v=ve;loss+=Ln+Math.max(0,Lt);contactLoss+=Ln;frictionLoss+=Math.max(0,Lt)
    active.set(key,i)
    if(!first)first={t,b,q,...h}
    if(jn>0){
     hit=h;imp+=jn;lastAny=t
     if(last!==h.side||prevHit!==h.aid){
      if(last===h.side)miss++
      events.push({t,b,q,side:h.side,tooth:h.aid,pallet:h.bid,j:jn,p:h.p,depth:h.depth,v,w})
      counts[+(h.side<0)]++;last=h.side;prevHit=h.aid;minQ=maxQ=q
      if(detail)frame(t,h)
     }
     else events.at(-1).j+=jn
    }
   }
   if(!changed||failure)break
   iter++
   cs=pairs(b,q)
  }
  peakIter=Math.max(peakIter,iter)
  for(let h of cs)maxIterDepth=Math.max(maxIterDepth,h.depth)
  let err=energy()-E0-T*(b-b0)+loss
  maxErr=Math.max(maxErr,Math.abs(err))
  if(maxIterDepth>m.R*1e-6)failure='多点拘束未収束'
  if(Math.abs(w)*dt>.04||!Number.isFinite(q+w))failure='刻み超過'
  if(b-b0>2*Pi*(m.maxTurns||12))failure='過走'
  if(v*oldDirection<0&&Math.abs(v)>1e-5)reversal++
  if(Math.abs(v)>1e-5)oldDirection=Math.sign(v)
  peakq=Math.max(q,peakq);lowq=Math.min(q,lowq);far=Math.max(far,b);ret=Math.max(ret,far-b)
  if(i%stride===0||i===N||failure)frame(t,hit)
 }
 let count=events.length,work=T*(b-b0),err=energy()-E0-work+loss
 const gaps=events.slice(1).map((e,i)=>e.t-events[i].t)
 const steps=events.slice(1).map((e,i)=>(e.b-events[i].b)/rad)
 const period=count>=5?2*(events.at(-1).t-events[2].t)/(count-3):null
 const summary={t,count,counts,miss,rev:reversal,lo:lowq/rad,hi:peakq/rad,angle:(b-b0)/rad,recoil:ret/rad,period,
 maxDepth,maxIterDepth,maxMove,peakIter,energy0:E0,energyEnd:energy(),work,loss,contactLoss,frictionLoss,err,errRatio:maxErr/(Math.abs(work)+E0||1),lastAny,
 minStep:Math.min(...steps),maxStep:Math.max(...steps),maxGap:Math.max(...gaps,0),failure}
 return {summary,events,frames,start}
}
