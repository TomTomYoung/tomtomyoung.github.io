// Usage: node verify.cjs /path/to/AltSpice [--write]
// Read the existing native designs and compare two independent integration schemes.
// Only the test copy of the mesh engine receives nonzero initial speeds.
'use strict';
const fs=require('node:fs'),vm=require('node:vm'),path=require('node:path'),assert=require('node:assert/strict');
const base=path.resolve(__dirname,'../../tools/altspice/clocks');
const read=f=>fs.readFileSync(path.join(base,f),'utf8');
vm.runInThisContext(read('alt.js'));
for(const f of ['solid-contact','escapement-models','escapement-map'])
  require(path.resolve(process.argv[2]||'../../../AltSpice',f+'.js'));
const src=read('escapement.js');
assert(src.includes('v=0,w=0'));
const sat=vm.runInNewContext(src.replace('v=0,w=0','v=opt.v,w=opt.w')+';({compute,detector})',{});
const data=[];
for(const {m,doc} of AltSolid.verges) {
  const model=JSON.parse(read('h0'+m.n+'/'+m.id+'.3d.json'));
  assert.deepEqual(model,doc);
  const rows=AltSolid.build(model);
  for(const mu of [.10,.35]) {
    const z=AltSolid.vergeMap.analyze(m,{mu});
    const k=AltSolid.vergeMap.setup(m,{mu,steps:z.steps});
    const pairs=sat.detector(rows,m,0);
    let depth=0;
    for(const frame of z.trace)
      for(const hit of pairs(frame.b,frame.q))depth=Math.max(depth,hit.depth);
    assert(depth<m.scale*5e-5);
    const runs=[];
    for(const ratio of [.95,1,1.05]) {
      // Slight clearance on the outgoing side avoids Float32 edge coincidence.
      const q=k.release-1e-8,g=k.face(q),v=z.x*ratio,ref=k.cycle(v);
      const input={mu,v,w:g.s*v,q:q*180/Math.PI,b:(g.b-1e-6)*180/Math.PI};
      const r=sat.compute(rows,{...m,duration:ref.period*1.18,samples:1e6},input);
      assert(!r.summary.failure,r.summary.failure);
      const a=r.frames.find((a,i)=>a.t>ref.period*.68&&a.q>=k.release&&r.frames[i-1].q<k.release);
      assert(a,'missing second crossing');
      const dtMs=1000*Math.abs(a.t-ref.period),dvPct=100*Math.abs(a.v/ref.next-1);
      assert(dtMs<.6 && dvPct<.06);
      runs.push({ratio,period:ref.period,meshPeriod:a.t,next:ref.next,meshNext:a.v,dtMs,dvPct});
    }
    const errors=z.returnPath.map(r=>+(100*(r.x/z.x-1)).toFixed(7));
    data.push({id:m.id,mu,dt:m.dt,depth,period:z.period,lambda:z.lambda,x:z.x,recover:z.recover,errors,runs});
    console.log(m.id,mu,z.recover,Math.max(...runs.map(a=>a.dtMs)),Math.max(...runs.map(a=>a.dvPct)));
  }
}
if(process.argv.includes('--write'))fs.writeFileSync(path.join(__dirname,'verification.json'),JSON.stringify(data,null,2)+'\n');
else{
  const saved=JSON.parse(fs.readFileSync(path.join(__dirname,'verification.json'),'utf8'));
  data.forEach((r,i)=>{
    assert.equal(r.id,saved[i].id);assert.equal(r.recover,saved[i].recover);
    for(const key of ['period','lambda','x'])assert(Math.abs(r[key]-saved[i][key])<1e-7);
  });
}
