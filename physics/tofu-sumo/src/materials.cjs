const food=require('../food.js'),assert=require('node:assert/strict');
global.document={createElement:()=>({getContext:()=>({createImageData:(width,height)=>({width,height,data:new Uint8ClampedArray(width*height*4)}),putImageData:im=>{assert(im.data.some(x=>x))}})})};
function check(b){
 const m=b.sample();
 assert(m.clean&&m.unique&&m.count===432);
 assert(m.extent<45&&m.velocity<500);
 return m;
}
for(const k of ['silk','cotton','pudding','konjac','agar','egg','slime']){
 const b=food(k);
 const initial=check(b);
 for(let i=0;i<60;i++)b.animate(1/60,0,0);
 b.image(18,0,0);
 const start=[...b.skinProfile().right];
 const cost=[];
 for(let i=0;i<64;i++){
  if(i%32===0)b.impulse(i>1?-100:100,80);
  b.animate(1/60,1.1,+(i<32));
  check(b);
  if(i%4===0){
    const t=performance.now();b.image(18,i+1,0);
    cost.push(performance.now()-t)
  }
 }
 const p=b.skinProfile();assert.notDeepEqual([...p.right],start);
 b.loadSurface(1,p.height*.47,55,20);
 const after=b.skinProfile();assert.notDeepEqual([...after.right],start);
 b.weaken(1);b.burst();
 assert(b.separated());
 for(let i=0;i<132;i++){
    b.animate(1/60,0,0);check(b);
    if([2,20,60].includes(i))b.image(18,i+70,0);
 }
 const m=check(b);
 if(k==='egg')assert(m.yolkOpen);
 else if(k==='agar'){assert.equal(m.parts,48);assert(m.largest<18)}
 else assert(m.parts>=4&&m.largest<=216);
 console.log(k,{medianDraw:cost.sort((a,b)=>a-b)[8].toFixed(2),...m});
 b.reset();assert(!b.separated());assert.deepEqual(check(b),initial);
}
