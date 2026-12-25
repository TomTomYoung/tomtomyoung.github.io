const fs=require('fs'),names=Object.keys(require('../arena.js').roster);
function summarize(dir){
 const data=names.flatMap((_,j)=>{try{return JSON.parse(fs.readFileSync(dir+'/row'+j+'.json'))}catch{return []}});
 const w=(i,j=-1)=>{
  const r=data.filter(q=>q.i!==q.j&&((q.i===i&&(j<0||q.j===j))||(q.j===i&&(j<0||q.i===j))));
  return r.length?Math.round(100*r.reduce((t,q)=>t+(q.win<0?.5:([q.i,q.j][q.win]===i?1:0)),0)/r.length):'-';
 };
 const sums={};for(let r of data)sums[r.reason]=(sums[r.reason]||0)+1;
 console.log(data.length,sums,'mean secs',data.reduce((v,q)=>v+q.sec,0)/data.length,'max residual,extent,speed',...['maxDepth','maxX','maxV'].map(k=>Math.max(...data.map(x=>x[k]))),'crosses',data.reduce((v,q)=>v+q.crossings,0));
 for(let i=0;i<7;i++)console.log(names[i].padEnd(9),w(i),names.map((_,j)=>('  '+w(i,j)).slice(-3)).join(' '));
}
module.exports=summarize;
if(require.main===module)summarize(process.argv[2]||'run');
