const {Bout,roster,neutral}=require('../arena.js'),assert=require('node:assert/strict');
const dt=1/120;
const match=()=>new Bout(['silk','silk']);
const sim=(g,n=1,a={},b={})=>{for(let i=0;i<n;i++)g.tick(dt,[{...neutral(),...a},{...neutral(),...b}],null)};
let g=match();
g.f[0].x=-501;g.f[1].x=501;sim(g);assert.equal(g.result.win,-1);
g=match();g.f[0].x=-501;sim(g);assert.equal(g.result.win,1);
g=match();g.f[1].x=501;sim(g);assert.equal(g.result.win,0);
g=match();g.f[1].x=282;sim(g,3601);assert.equal(g.result.win,0);assert.equal(g.result.reason,'時間切れ');
g=match();sim(g,3601);assert.equal(g.result.win,-1);
g=match();g.f[0].x=-100;g.f[1].x=100;sim(g,1,{press:true},{press:true});assert(g.f[0].v<0&&g.f[1].v>0);assert.equal(g.f[0].v,-g.f[1].v);
g=match();g.f[0].x=-100;g.f[1].x=100;sim(g,1,{press:true},{block:true});assert(g.f[0].stun>0&&g.f[1].stun===0);
g=match();g.f[0].x=-100;g.f[1].x=100;sim(g,80,{press:true,hold:true},{block:true});assert.equal(g.f[0].charge,1);sim(g,1,{},{block:true});assert(g.f[1].v>800);
g=match();g.f[0].x=-100;g.f[1].x=100;sim(g,41,{hold:true,press:true});sim(g,1,{hold:true},{press:true});assert(g.f[0].wind&&g.f[0].stun===0);
g=match();g.f[0].x=-100;g.f[1].x=100;sim(g,1,{jump:true,move:1});sim(g,23,{move:1});assert(g.f[0].z>100);sim(g,1,{press:true});assert(g.f[0].dives);sim(g,12);assert(g.f[1].stun>0);
g=match();sim(g,1,{jump:true,move:1});sim(g,45,{move:1},{move:-1});assert(g.f[0].z>130);
console.log('Ring outs, draws, timer, symmetry, parries, guard breaks, absorption, jumping and slam: PASS');
// Distinct rule edges and a fracture from an actual strike while still inside.
for(const k of Object.keys(roster)){
 const m=new Bout(['silk',k]);
 m.f[0].x=-96;m.f[1].x=96;
 m.f[1].damage=.97;m.f[1].model.weaken(.97);
 sim(m,1,{press:true});
 assert.equal(m.result.win,0);assert(!m.f[1].out&&m.f[1].broken&&m.f[1].model.separated());
 assert.equal(m.result.reason,k==='agar'?'束の断裂':k==='egg'?'黄身の破裂':'破断');
 assert.equal(m.f[1].model.sample().count,432);
 m.reset();
 assert(!m.f.some(p=>p.damage||p.broken||p.model.separated()));
}
g=match();g.f[0].x=-500;sim(g);assert(!g.result);
g=match();g.f[0].x=-501;g.f[1].damage=1;sim(g);assert.equal(g.result.win,-1);
g=match();g.f[0].damage=g.f[1].damage=1;sim(g);assert.equal(g.result.win,-1);
g=match();g.f[0].x=-190;g.f[1].x=190;
g.f[0].v=2560;g.f[1].v=-2560;
for(let i=0;i<50;i++){sim(g);assert(g.f[0].x<g.f[1].x)}
// A head-on dive must land on the roof, including when guard is cancelled.
for(const [top,base] of [['silk','egg'],['cotton','slime']]){
 const g=new Bout([top,base]);
 const [a,b]=g.f;
 a.x=-1;b.x=0;b.guard=true;b.brace=.5;
 a.z=b.height+2;a.vz=-1540;a.v=320;a.dives=true;
 sim(g,2,{},{block:true});
 assert(b.stun>0);assert(a.z>=b.z+b.height);assert(Math.abs(a.x-b.x)<10);
}
console.log('7 contact fractures, resets, strict boundary, simultaneous losses, fast impacts, roof rebound: PASS');
// The two original mid-air crossing regressions. Both bots must make
// decisions on the same clock; the seed is restored before constructing.
for(const [key,level,types] of [[44734785,1,['silk','egg']],[213800434,2,['slime','cotton']]]){
 let state=key, frames=0;
 const rng=()=>((state=Math.imul(1664525,state)+1013904223|0)>>>0)/4294967296;
 const g=new Bout(types,undefined,rng);
 while(!g.result&&frames++<4600){
  const [a,b]=g.f,prev=b.x-a.x;
  g.tick(dt,[g.freeze?neutral():g.brain(dt,level,0),neutral()],level);
  if((b.x-a.x)*prev<0)assert(a.z>=b.z+b.height||b.z>=a.z+a.height);
 }
 assert.ok(g.result);
}
console.log('Original two airborne regression seeds: PASS');
