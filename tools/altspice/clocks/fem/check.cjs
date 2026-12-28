// Reconstruct force by differencing a much finer motion history along the wheel axis.
// Run: node check.cjs 3 /absolute/path/to/AltSpice
'use strict';
const path=require('node:path'),assert=require('node:assert/strict');
global.AltSolid={};
const n=+process.argv[2];
for(const f of ['solid-contact','escapement-models','escapement-map'])require(path.resolve(process.argv[3],f+'.js'));
const info=require('../h0'+n+'/loads.json'), {m}=AltSolid.verges[n-3],map=AltSolid.vergeMap;
const r=map.analyze(m),k=map.setup(m,{steps:640*16}),trace=[];
k.cycle(r.x,trace);
for(const [key,c] of Object.entries(info.cases)){
  let j=trace.reduce((best,a,i)=>Math.abs(a.t-c.t)<Math.abs(trace[best].t-c.t)?i:best,0);
  const step=key==='catch'?1:0;
  const a=trace[j+step-1],b=trace[j+step],d=trace[j+step+1];
  assert(a.phase==='接触'||a.phase==='受け');
  assert(b.phase==='接触'&&d.phase==='接触');
  const acc=step?(-3*a.w+4*b.w-d.w)/(d.t-a.t):(d.w-a.w)/(d.t-a.t);
  const [x,y]=c.point;
  const arm=(-y*(c.normal[0]-m.mu*c.tangent[0])+x*(c.normal[1]-m.mu*c.tangent[1]))/1000;
  const force=(m.J*acc-m.T)/arm;
  const delta=Math.abs(force/c.force-1);
  console.log(info.id,key,'force_N',force,'relative_difference',delta);
  assert(delta<.002);
}
