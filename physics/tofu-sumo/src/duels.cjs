// Each worker plays one row. No display mocks or simplified collision solver.
const {Bout,roster,neutral,overlap}=require('../arena.js');
const assert=require('node:assert/strict'),fs=require('node:fs');
const names=Object.keys(roster),dt=1/120;
function run(i,count,seed,dir){
 const rows=[];
 let randomState;
 const rng=()=>((randomState=Math.imul(1664525,randomState)+1013904223|0)>>>0)/4294967296;
 for(let j=0;j<7;j++){
  let g;
  for(let n=0;n<count;n++){
   const key=seed+((i*7+j)*1000+n)*7351;
   randomState=key;
   const level=[1,2,1,0,2,1,0,2,0][n%9];
   if(!g)g=new Bout([names[i],names[j]],undefined,rng);
   else g.reset();
   let frames=0,maxX=0,maxV=0,maxDepth=0,breaches=0;
   function inspect(){
    for(const p of g.f){
     const m=p.model.sample();
     assert.ok(m.unique&&m.count===432);
     assert.ok(m.clean&&m.extent<55&&m.velocity<500);
     maxX=Math.max(maxX,m.extent);maxV=Math.max(maxV,m.velocity);
     assert.ok(Number.isFinite(p.x+p.v+p.z+p.vz+p.damage+p.height)&&Math.abs(p.v)<5000&&Math.abs(p.vz)<5000);
    }
   }
   inspect();
   while(!g.result&&frames++<4600){
     const [a,b]=g.f,prev=a.x-b.x;
     const c=g.freeze>0?neutral():g.brain(dt,level,0);
     g.tick(dt,[c,neutral()],level);
     if((a.x-b.x)*prev<0&&a.z<b.z+b.height&&b.z<a.z+a.height)breaches++;
     const patch=overlap(a,b,Math.sign(b.x-a.x)||1); if(patch)maxDepth=Math.max(maxDepth,patch.span-Math.abs(a.x-b.x));
     if(!(frames%24))inspect();
   }
   assert.ok(g.result);inspect();
   maxDepth=Math.max(maxDepth,g.maxPenetration);
   assert.ok(!breaches&&maxDepth<1e-5,JSON.stringify({i,j,key,breaches,maxDepth}));
   rows.push({i,j,n,key,level,win:g.result.win,reason:g.result.reason,sec:+g.elapsed.toFixed(3),contacts:g.contacts,
    crossings:g.crossings,breaches,maxDepth,maxX:+maxX.toFixed(4),maxV:+maxV.toFixed(4),damage:g.f.map(p=>+p.damage.toFixed(3))});
  }
  fs.writeFileSync(dir+'/row'+i+'.json',JSON.stringify(rows));
 }
}
const [count='18',seed='569977',dest='run',worker]=process.argv.slice(2);
if(worker!==undefined)run(+worker,+count,+seed,dest);
else{
 fs.mkdirSync(dest,{recursive:true});
 const {spawn}=require('node:child_process');
 let done=0;
 for(let i=0;i<7;i++)spawn(process.execPath,[__filename,count,seed,dest,i],{stdio:'inherit'}).on('exit',code=>{
  if(code!==0)process.exitCode=1;
  if(++done===7&&!process.exitCode)require('./summary.cjs')(dest)
 });
}
