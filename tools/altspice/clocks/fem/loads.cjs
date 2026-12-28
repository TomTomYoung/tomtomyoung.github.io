// node loads.cjs 3 /path/to/AltSpice > ../h03/loads.json
// Forces use the same angular constraint as escapement-map.js. No impulse divided by dt.
'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict'),vm=require('node:vm');
const n=Number(process.argv[2]), base=path.resolve(process.argv[3]);
vm.runInThisContext(fs.readFileSync(path.resolve(__dirname,'../alt.js'),'utf8'));
for(const mod of ['solid-contact','escapement-models','escapement-map'])require(path.join(base,mod+'.js'));
const {m,doc}=AltSolid.verges[n-3];
assert.deepEqual(doc,JSON.parse(fs.readFileSync(path.resolve(__dirname,'../h0'+n+'/'+m.id+'.3d.json'))));
const S=AltSolid,{PI,hypot,sin,cos,abs}=Math, D=PI/180;
const rows=S.build(doc),row=id=>rows.find(r=>r.p.id===id);
const k=S.vergeMap.setup(m,{steps:640}),r=S.vergeMap.analyze(m);
assert(r.stable);
const first=k.half(r.x).hit, hit=r.trace.find(a=>a.phase==='受け');
const tooth=row(m.teeth[0]),pallet=row(m.pals[0]);
const A=tooth.p,P=pallet.p;
const near=(a,b)=>assert(abs(a-b)<1e-5, [a,b].join(' != '));
assert(A.type==='extrude'&&P.type==='extrude');
assert(A.finish.kind==='真鍮'&&P.finish.kind==='樹脂');
const born=R=>S.contact.vertices(R.g);
const V=born(tooth),W=born(pallet);
assert(V.length===6&&W.length===8);
// Reconstruct exact prism corners from the original extrusion dimensions, then
// match all corners with the actual world-space triangles before using them.
const prof=p=>p.profile.split(/\s+/).map(s=>s.split(',').map(Number));
const tri=prof(A),rec=prof(P);
const L=Math.max(...rec.map(p=>p[1]))-Math.min(...rec.map(p=>p[1]));
const a=Math.max(...rec.map(p=>p[0])),H=P.pivot[2],beta=-P.ry*D;
near(L,m.L);near(a,m.thickness/2);near(H,m.H);
const mnY=P.y-P.height/2,mxY=P.y+P.height/2;
const mid=i=>(Math.min(...tri.map(p=>p[i]))+Math.max(...tri.map(p=>p[i])))/2;
const h=H-(A.z-mid(1)+Math.max(...tri.map(p=>p[1])));
near(h,m.tipgap);
function geom(b,q){
 const u=beta+q,c=cos(u),s=sin(u),T=[],B=[];
 for(let yy of [A.y-A.height/2,A.y+A.height/2]){
   for(let [xx,zz] of tri){
    let x=A.x-mid(0)+xx;
    T.push([x*cos(b)+yy*sin(b),yy*cos(b)-x*sin(b),A.z+mid(1)-zz]);
   }
 }
 for(let y of [mnY,mxY])for(let [t,l] of rec)
   B.push([t*c+(l+L/2)*s,y,H+t*s-(l+L/2)*c]);
 return {T,B};
}
const baseGeometry=geom(0,0);
for(let [ref,actual] of [[baseGeometry.T,V],[baseGeometry.B,W]])for(const p of ref)
 near(Math.min(...actual.map(a=>hypot(...p.map((x,i)=>x-a[i])))),0);
function frame({q,v,b,w,t}){
 const g=k.face(q),{x,y,z,s,A,B,ds}=g,u=q+beta,
   dx=z-y*s,dy=x*s,dz=x,slip=Math.sign(v)/hypot(dx,dy,dz),mu=m.mu,
   C=A-mu*slip*(-y*dx+x*dy),E=B-mu*slip*(z*dx+x*dz),
   f=(-m.gravity*sin(q)-m.k*q-m.drag*v-m.F*Math.sign(v))/m.I,
   p=(m.T/m.J-s*f-ds*v*v)/(s*E/m.I-C/m.J),
   qdd=f+E*p/m.I,bdd=(m.T+C*p)/m.J;
 near(b,g.b);near(w,s*v);near(s*qdd+ds*v*v,bdd);
 const point=[x,y,H-z],normal=[cos(u),0,sin(u)];
 const {T:tooth,B:pallet}=geom(b,q);
 near(Math.min(...tooth.map(a=>hypot(...point.map((t,i)=>t-a[i])))),0);
 return {t,q,b,v,w,qdd,bdd,alpha:u,force:p*1000,point,normal,tangent:[dx*slip,dy*slip,dz*slip],tooth,pallet};
}
let contact=r.trace.filter(x=>x.phase==='接触'&&x.t<r.period/2&&x.q+beta>0);
const closest=(arr,key)=>arr.reduce((a,x)=>key(a)<key(x)?a:x);
const cases={catch:frame(hit),
 inner:frame(closest(contact.filter(x=>x.v>0),x=>abs(x.q+beta-.5*Math.asin(a/h)))),
 center:frame(closest(contact.filter(x=>x.v>0),x=>abs(x.q))),
 high:closest(contact.map(frame),x=>-x.force)};
const {A:na,B:nb}=k.face(first.q);
const closing=-(na*first.w+nb*first.v)/1000;
const eff=1e6/(na*na/m.J+nb*nb/m.I);
const impact={closing,eff,energyNmm:500*eff*closing**2,pre:first};
for(const f of Object.values(cases))assert(f.force>0&&f.alpha>0);
console.log(JSON.stringify({id:m.id,L,a,h,beta,H,scale:m.scale,mu:m.mu,period:r.period,parts:[A.id,P.id],toothMat:A.finish.kind,palletMat:P.finish.kind,impact,cases},null,2));
