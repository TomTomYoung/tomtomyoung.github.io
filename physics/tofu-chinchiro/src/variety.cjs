const {Throw,upper,rot,normals,len,sub,materials,bowls,profile,bowlFloor,makeDie,collide}=require('../dice.js'),assert=require('node:assert/strict');
const keys=Object.keys(materials);
const times=Number(process.argv[2])||1;
let seed=25252;function rnd(){return (seed=seed*48271%2147483647)/2147483647}
let m=0,unstable=0,totalOut=0;
for(let key of Object.keys(bowls)){
 const b=bowls[key];let count=0,out=0,bad=0,t=0,tip=0,high=0,bound=0,coll=0,num=Array(7).fill(0),weakOut=0,strongOut=0;
 for(let k=0;k<36;k++){
  const a=k*Math.PI/18,x=Math.cos(a),y=Math.sin(a),r=b.rimR/profile(b,x,y)[0];
  assert.ok(Math.abs(bowlFloor(b,r*x,r*y)-b.rimH)<1e-6);
 }
 for(let i=0;i<keys.length;i++)for(let j=0;j<keys.length;j++)for(let l=0;l<keys.length;l++)for(let repeat=0;repeat<times;repeat++){
  const type=[keys[i],keys[j],keys[l]],power=((i+j+l+repeat)%2===0)?.37:1;
  const roll=new Throw(type,power,rnd,false,key);
  while(!roll.done)roll.step();
  if(roll.values.includes(0)){out++;if(power===1)strongOut++;else weakOut++}
  t+=roll.t;count++;if(roll.cocked)bad++;
  for(let d of roll.dice){
   assert(d.p.every(Number.isFinite)&&d.w.every(Number.isFinite)&&d.q.every(Number.isFinite));
   num[roll.values[d.i]]++;
   if(d.out)continue;
   if(rot(d.q,normals[upper(d)])[2]<.96)tip++;
   if(d.p[2]>1)high++;
   if(profile(b,d.p[0],d.p[1])[0]>b.rimR+.05)bound++;
   for(let q of roll.dice)if(q!==d&&!q.out&&len(sub(d.p,q.p))<.96)coll++;
  }
 }
 assert.equal(bound,0);assert.equal(coll,0);assert.equal(high,0);assert.ok(tip<=bad);
 console.log(key,count,'out',weakOut,strongOut,'time',(t/count).toFixed(2),'cocked',bad,'tilted',tip,'high',high,'outside',bound,'overlap',coll,'faces',num.join(' '));
 m+=count;unstable+=bad;totalOut+=out;
}
console.log({m,unstable,totalOut});
