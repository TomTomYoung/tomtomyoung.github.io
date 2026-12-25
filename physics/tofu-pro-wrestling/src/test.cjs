'use strict';
const assert=require('node:assert/strict'),{Fight,roster,signature}=require('../arena.js'),createFood=require('../food.js');
const all=Object.keys(roster);
let seed=20261225;
function rng(){return (seed=seed*48271%2147483647)/2147483647}
let rounds=0,steps=0;
function check(g){
 for(let p of g.p){
  assert.ok([p.hp,p.x,p.v,p.h,p.vy,p.rot,p.power,p.age,g.time].every(Number.isFinite));
  assert.ok(Math.abs(p.x)<=448.01&&p.h>=-.0001&&p.hp>=0&&p.hp<=100&&p.power>=0&&p.power<=100)
 }
 steps++
}
function frame(g,a={},b={},n=1){while(n-->0&&!g.result){g.step([a,b]);check(g)}}
function test(A,B,tech){
 const g=new Fight([A,B],true,1,rng),[a,b]=g.p;rounds++;
 a.x=-100;b.x=100;if(tech==='finisher')a.power=100;
 frame(g,{x:true});assert.equal(g.hold?.kind,'grab');
 if(tech==='counter'){frame(g,{},{},7);frame(g,{},{blockTap:true});assert.equal(!!g.hold,A==='slime');return}
 frame(g,tech==='slam'?{z:true}:tech==='whip'?{x:true,d:1}:{x:true});
 if(tech==='whip'){
  for(let j=0;j<165&&!g.result&&b.state!=='down';j++)frame(g,{z:b.state==='bounce'&&b.x-a.x<=344});
  assert.ok(g.events.some(e=>e.kind==='rope'));assert.ok(g.events.some(e=>e.name==='ラリアット'&&e.kind==='hit'),A+' '+B);
 }else{
  frame(g,{},{},84);
  if(tech==='finisher')assert.ok(g.events.some(e=>e.kind==='hit'&&e.name===signature[A]));
 }
 assert.equal(b.state,'down',tech+' / '+A+' / '+B);
 assert.ok(b.hp<100);
 for(let j=0;j<68&&!g.hold;j++)frame(g,{d:Math.sign(b.x-a.x),x:Math.abs(b.x-a.x)<310});
 assert.equal(g.hold?.kind,'pin');
 if(tech==='escape'){
  frame(g,{},{},31);frame(g,{},{z:true});assert.equal(g.hold,null);assert.equal(g.result,undefined);return
 }
 frame(g,{},{},175);assert.equal(g.result?.winner,0);assert.equal(g.result?.reason,'3カウント')
}
for(let A of all)for(let B of all)for(let move of ['finisher','whip','suplex','slam','counter','escape'])test(A,B,move);
console.log('49 pairs x 6 scenarios:',rounds);
const summary={};let specials=0,red=0;const hp=[];
for(let a of all)for(let b of all)for(let lvl of [0,1,2])for(let mode of [0,1,2,3]){
 const g=new Fight([a,b],false,lvl,rng);
 let aiTime=0;
 for(let j=0;j<5410&&!g.result;j++){
  const [p,q]=g.p,d=Math.abs(q.x-p.x),mine=g.hold?.a===p;
  let u={};
  if(mode===1&&j%18===0)u.z=true;
  if(mode===2&&j%18===0)u.x=true;
  if(mode===3){
   if(g.hold?.kind==='pin'&&!mine)u.z=g.pinData().cursor>.5&&g.hold.ai>.28;
   else if(g.hold?.kind==='grab'&&mine)u.x=true;
   else if(d>233)u.d=p.dir;
   else if(j%11===0){if(q.state==='down'||rng()<.52)u.x=true;else u.z=true}
  }
  frame(g,u);if(g.events.some(e=>e.kind==='special'))specials++;
  g.events.length=0
 }
 assert.ok(g.result);const k=g.result.reason;summary[k]=(summary[k]||0)+1;
 if(mode===0)assert.equal(g.result.winner,1);
 if(g.result.winner===0)red++;
}
console.log('588 CPU matches',summary,'1P wins',red,'specials',specials,'steps',steps);
const out=[];
for(const type of all){
 const m=createFood(type);
 for(let t=0;t<105;t++){
  if(t%26===0){m.weaken(t/110);m.loadSurface(1,m.skinProfile().height*.57,94,58);m.impulse(-57,68)}
  if(t===84)m.burst(1);m.animate(1/60,Math.sin(t*.4)*2,.28);
  let sample=m.sample();assert.ok(sample.clean&&sample.unique&&sample.count===432)
 }
 out.push([type,m.sample().parts,m.separated()])
}
console.log('material integrity:',out)
// Same pairs with the 432 point lattice feeding the distance and reach checks.
for(const a of all)for(const b of all){
 const g=new Fight([a,b],true,1,rng),models=[createFood(a),createFood(b)];
 const [p,q]=g.p;p.x=-103;q.x=103;
 for(let j=0;j<6;j++){
  models[1].impulse(-36,26);models[1].animate(.016,1.8,.15);g.sampleBodies(models);
  frame(g)
 }
 assert.ok([p.radius,q.radius].every(r=>80<=r&&r<=114));
 frame(g,{x:true});assert.equal(g.hold?.kind,'grab');frame(g,{x:true});frame(g,{},{},77);
 assert.equal(q.state,'down');frame(g,{x:true});frame(g,{},{},177);
 assert.equal(g.result.reason,'3カウント')
}
let draw=new Fight(['silk','egg'],true,1,rng);
frame(draw,{},{},5402);assert.equal(draw.result.winner,-1);assert.equal(draw.result.reason,'時間切れ判定');
console.log('49 live contact tests and a timed draw passed')
