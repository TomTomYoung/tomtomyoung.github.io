const {Throw,upper,rot,normals,len,sub}=require('../dice.js');
let seed=1231244;function rnd(){return (seed=seed*48271%2147483647)/2147483647}
for(let type of ['silk','cotton'])for(let power of [.26,.5,1]){
 let count=+process.argv[2]||65,out=0,bad=0,t=0,tip=0,high=0,bound=0,coll=0,num=Array(7).fill(0);
 for(let k=0;k<count;k++){
  const roll=new Throw(type,power,rnd,false);
  while(!roll.done)roll.step();
  if(roll.values.includes(0))out++;t+=roll.t;if(roll.cocked)bad++;
  for(let d of roll.dice){
   num[roll.values[d.i]]++;
   if(d.out)continue;
   if(rot(d.q,normals[upper(d)])[2]<.96)tip++;if(d.p[2]>1)high++;
   if(Math.hypot(...d.p.slice(0,2))>2.06)bound++;
   for(let q of roll.dice)if(q!==d&&!q.out&&len(sub(d.p,q.p))<.98)coll++;
  }
 }
 console.log(type,power,'out',out,'time',(t/count).toFixed(2),'cocked',bad,'tilted',tip,'high',high,'bound',bound,'overlap',coll,num.join(' '))
}
