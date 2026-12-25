'use strict';
const assert=require('node:assert/strict'),{materials,Throw,judge,settle,upper,normals,rot,tableau,sub,len}=require('../dice.js');
const counts={},all=[];
for(let a=1;a<=6;a++)for(let b=1;b<=6;b++)for(let c=1;c<=6;c++){
 const v=[a,b,c],k=judge(v),out=judge(v,true),s=v.slice().sort().join('');
 counts[k.rank]=(counts[k.rank]||0)+1;all.push(out);
 let same=v.find(x=>v.filter(y=>y===x).length===2);
 let expected=a===b&&b===c?(a===1?14:7+a):same?v.find(x=>x!==same):s==='456'?7:s==='123'?-2:0;
 assert.equal(k.rank,expected);assert.equal(Boolean(k.retry),expected===0);assert(!out.retry);
 assert.equal(out.rate,expected===14?5:expected>=9?3:expected===-2||expected===7?2:1);
 if(k.retry)assert.equal(settle(k),null)
}
assert.equal(counts[0],108);assert.equal(counts[7],6);assert.equal(counts[14],1);assert.equal(counts[-2],6);
for(let x=1;x<=6;x++)assert.equal(counts[x],15);
for(let p of all)for(let q of all){
 const outcome=settle(p,q);
 if(p.rank>=6||p.rank<=1){assert.equal(outcome.dealer,p.rank>=6);assert.equal(outcome.rate,p.rate)}
 else{
  assert.equal(settle(p,null),null);assert.equal(outcome.dealer,p.rank===q.rank?null:p.rank>q.rank);
  assert.equal(outcome.rate,q.rate)
 }
}
for(let a of [[0,1,1],[1,0,1],[1,1,0],[0,0,0]]){
 assert.equal(judge(a).rank,-3);assert.equal(settle(judge(a)).dealer,false);assert.equal(settle(judge([1,1,4]),judge(a)).dealer,true)
}
assert.deepEqual(tableau('silk').map(upper),[1,5,3]);
console.log('216 triples and 46,656 ordered comparisons OK');
let seed=782139;const rand=()=>((seed=seed*16807%2147483647)/2147483647);
for(let type of Object.keys(materials)){
 let wobble=0,done=0;
 for(let n=0;n<24;n++){
  let s=seed,roll=new Throw(type,n%2?1:.37,rand);
  for(let t=0;t<800&&!roll.done;t++){
   roll.step();for(const d of roll.dice){assert(d.p.every(Number.isFinite)&&d.q.every(Number.isFinite));wobble=Math.max(wobble,Math.abs(d.mesh.squeeze))}
  }
  assert(roll.done);assert(!roll.cocked);
  for(let d of roll.dice){
   assert(d.mesh.p.every(Number.isFinite));
   if(d.out){assert.equal(roll.values[d.i],0);continue}
   assert.equal(upper(d),roll.values[d.i]);assert(rot(d.q,normals[upper(d)])[2]>.962);
   for(let e of roll.dice)if(d.i!==e.i&&!e.out)assert(len(sub(d.p,e.p))>.967)
  }
  seed=s;let fast=new Throw(type,n%2?1:.37,rand,false);while(!fast.done)fast.step();
  assert.deepEqual(roll.values,fast.values);done++
 }
 console.log(type,'deformation runs',done,'peak compression',wobble.toFixed(3))
}

// Contact at the center of two faces. The lighter cube should move farther
// from the contact, without gaining any linear momentum as a pair.
{
 const {makeDie,collide}=require('../dice.js');
 function strike(incoming,resting){
  const a=makeDie(0,incoming,1,0,-.48,0),b=makeDie(1,resting,1,0,.48,0);
  a.v[0]=2;
  const momentum=()=>a.mat.mass*a.v[0]+b.mat.mass*b.v[0],before=momentum();
  collide(a,b);
  assert.ok(Math.abs(before-momentum())<1e-9);
  assert.ok(Math.abs(b.p[0]-a.p[0]-1)<1e-9);
  return [a.v[0],b.v[0]]
 }
 const [steel,light]=strike('steel','pudding'),[pudding,heavy]=strike('pudding','steel');
 assert.ok(steel>0&&pudding<0);
 assert.ok(light>heavy*4);
 console.log('Mass and rebound OK', {steel,light,pudding,heavy});
}
