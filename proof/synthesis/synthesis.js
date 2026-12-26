(()=>{
'use strict'
// Coefficients are in ascending degree, padded up to degree 4 in the product.
const words=k=>k===0?['']:words(k-1).flatMap(w=>[...'SDQ'].map(c=>w+c));
function mul(a,b){
 const c=Array(a.length+b.length-1).fill(0);
 for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];
 return c;
}
function polynomial(w,square){
 let a=square?[4,4,1]:[2,1];
 for(const op of w){
  if(op==='S')a[0]++;
  else if(op==='D')a=a.map(x=>2*x);
  else if(op==='Q')a=mul(a,a);
  else throw Error(op);
 }
 if(!a.every(Number.isSafeInteger))throw Error('integer bound');
 return a;
}
const evaluate=(w,t)=>[...w].reduce((a,c)=>c==='Q'?a*a:c==='D'?2n*a:a+1n,BigInt(t));
const check=(b,m)=>{if(!b)throw Error(m)};
function prime(n){
 if(n<2n||n>60000n)return false;
 for(let i=2n;i*i<=n;i++)if(n%i===0n)return false;
 return true;
}
function witness(w,square){
 for(let r=2;r<=12;r++){
  const t=square?r*r:r,v=evaluate(w,t);
  if(prime(v))return {r,t,value:Number(v)};
 }
 return null;
}
function candidates(cap=16){
 check(Number.isInteger(cap)&&cap>=2&&cap<=16,'cap');
 const list=[];
 for(let a=2;a<=cap;a++)for(let b=0;b<=cap;b++)for(let c=0;c<=cap;c++)list.push([a,b,c]);
 return list;
}
// Enumerate every unordered pair once. Only the requested product signatures
// are retained. No known identity or previously discovered proof is input.
function scan(targets,cap=16){
 const list=candidates(cap),n=list.length;
 const tree=new Map();
 const records=targets.map(p=>{
   const row={cuts:[n*(n+1)/2,0,0,0,0,0],pairs:[]};
   if(p.length>5)return row;
   let t=tree;
   for(let i=0;i<5;i++){
    const k=p[i]||0;
    if(!t.has(k))t.set(k,{hits:0,next:new Map(),solutions:[]});
    t=t.get(k).next;
   }
   return row;
 });
 for(let l=0;l<n;l++){
  const [a,b,c]=list[l];
  for(let r=l;r<n;r++){
   const [d,e,f]=list[r];
   let t=tree.get(a*d);if(!t)continue;t.hits++;
   t=t.next.get(a*e+b*d);if(!t)continue;t.hits++;
   t=t.next.get(a*f+b*e+c*d);if(!t)continue;t.hits++;
   t=t.next.get(b*f+c*e);if(!t)continue;t.hits++;
   t=t.next.get(c*f);if(!t)continue;t.hits++;t.solutions.push([list[l],list[r]]);
  }
 }
 for(const [j,p] of targets.entries()){
  if(p.length>5)continue;
  let t=tree;
  for(let i=0;i<5;i++){
   const state=t.get(p[i]||0);records[j].cuts[i+1]=state.hits;
   if(i===4)records[j].pairs=state.solutions;
   t=state.next;
  }
 }
 return records;
}
function discover(){
 const inputs=[false,true].flatMap(square=>[1,2,3].flatMap(words).map(w=>({w,square,p:polynomial(w,square)})));
 const scans=scan(inputs.map(g=>g.p));
 const entries=inputs.map((g,i)=>({...g,...scans[i],key:(g.square?'W':'A')+'_'+g.w}));
 const table=entries.filter(e=>e.w.length===3).map(e=>{
   const d=e.pairs.length?e:[1,2].map(i=>entries.find(v=>!v.square&&v.w===e.w.slice(i))).find(v=>v.pairs.length);
   const bad=witness(e.w,e.square);
   check(!(d&&bad),'conflicting certificates');
   return {...e,route:!d?bad?'refuted':'none':d===e?'direct':'cut',piece:d?.key,cut:d?3-d.w.length:0,bad,ref:'goal_'+e.key};
 });
 return {entries,table};
}

const db={"entries":[{"w":"S","square":false,"p":[3,1],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"A_S"},{"w":"D","square":false,"p":[4,2],"cuts":[9398280,41905,289,1,1,1],"pairs":[[[2,0,0],[2,1,0]]],"key":"A_D"},{"w":"Q","square":false,"p":[4,4,1],"cuts":[9398280,41905,442,1,1,1],"pairs":[[[2,1,0],[2,1,0]]],"key":"A_Q"},{"w":"SS","square":false,"p":[4,1],"cuts":[9398280,41905,0,0,0,0],"pairs":[],"key":"A_SS"},{"w":"SD","square":false,"p":[6,2],"cuts":[9398280,83521,289,1,1,1],"pairs":[[[2,0,0],[3,1,0]]],"key":"A_SD"},{"w":"SQ","square":false,"p":[9,6,1],"cuts":[9398280,41905,442,1,1,1],"pairs":[[[3,1,0],[3,1,0]]],"key":"A_SQ"},{"w":"DS","square":false,"p":[5,2],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"A_DS"},{"w":"DD","square":false,"p":[8,4],"cuts":[9398280,83521,578,2,2,2],"pairs":[[[2,0,0],[4,2,0]],[[2,1,0],[4,0,0]]],"key":"A_DD"},{"w":"DQ","square":false,"p":[16,16,4],"cuts":[9398280,125426,1598,6,4,4],"pairs":[[[2,0,0],[8,8,2]],[[2,1,0],[8,4,0]],[[4,0,0],[4,4,1]],[[4,2,0],[4,2,0]]],"key":"A_DQ"},{"w":"QS","square":false,"p":[5,4,1],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"A_QS"},{"w":"QD","square":false,"p":[8,8,2],"cuts":[9398280,83521,867,3,2,2],"pairs":[[[2,0,0],[4,4,1]],[[2,1,0],[4,2,0]]],"key":"A_QD"},{"w":"QQ","square":false,"p":[16,32,24,8,1],"cuts":[9398280,125426,2754,27,5,1],"pairs":[[[4,4,1],[4,4,1]]],"key":"A_QQ"},{"w":"SSS","square":false,"p":[5,1],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"A_SSS"},{"w":"SSD","square":false,"p":[8,2],"cuts":[9398280,83521,289,1,1,1],"pairs":[[[2,0,0],[4,1,0]]],"key":"A_SSD"},{"w":"SSQ","square":false,"p":[16,8,1],"cuts":[9398280,125426,1020,1,1,1],"pairs":[[[4,1,0],[4,1,0]]],"key":"A_SSQ"},{"w":"SDS","square":false,"p":[7,2],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"A_SDS"},{"w":"SDD","square":false,"p":[12,4],"cuts":[9398280,167042,578,2,2,2],"pairs":[[[2,0,0],[6,2,0]],[[3,1,0],[4,0,0]]],"key":"A_SDD"},{"w":"SDQ","square":false,"p":[36,24,4],"cuts":[9398280,208947,1887,3,3,3],"pairs":[[[3,1,0],[12,4,0]],[[4,0,0],[9,6,1]],[[6,2,0],[6,2,0]]],"key":"A_SDQ"},{"w":"SQS","square":false,"p":[10,6,1],"cuts":[9398280,83521,289,0,0,0],"pairs":[],"key":"A_SQS"},{"w":"SQD","square":false,"p":[18,12,2],"cuts":[9398280,167042,1156,2,2,2],"pairs":[[[2,0,0],[9,6,1]],[[3,1,0],[6,2,0]]],"key":"A_SQD"},{"w":"SQQ","square":false,"p":[81,108,54,12,1],"cuts":[9398280,41905,1887,13,3,1],"pairs":[[[9,6,1],[9,6,1]]],"key":"A_SQQ"},{"w":"DSS","square":false,"p":[6,2],"cuts":[9398280,83521,289,1,1,1],"pairs":[[[2,0,0],[3,1,0]]],"key":"A_DSS"},{"w":"DSD","square":false,"p":[10,4],"cuts":[9398280,83521,289,1,1,1],"pairs":[[[2,0,0],[5,2,0]]],"key":"A_DSD"},{"w":"DSQ","square":false,"p":[25,20,4],"cuts":[9398280,41905,731,1,1,1],"pairs":[[[5,2,0],[5,2,0]]],"key":"A_DSQ"},{"w":"DDS","square":false,"p":[9,4],"cuts":[9398280,41905,0,0,0,0],"pairs":[],"key":"A_DDS"},{"w":"DDD","square":false,"p":[16,8],"cuts":[9398280,125426,1020,3,3,3],"pairs":[[[2,0,0],[8,4,0]],[[2,1,0],[8,0,0]],[[4,0,0],[4,2,0]]],"key":"A_DDD"},{"w":"DDQ","square":false,"p":[64,64,16],"cuts":[9398280,125426,2754,11,5,5],"pairs":[[[4,0,0],[16,16,4]],[[4,2,0],[16,8,0]],[[4,4,1],[16,0,0]],[[8,0,0],[8,8,2]],[[8,4,0],[8,4,0]]],"key":"A_DDQ"},{"w":"DQS","square":false,"p":[17,16,4],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"A_DQS"},{"w":"DQD","square":false,"p":[32,32,8],"cuts":[9398280,167042,2312,8,5,5],"pairs":[[[2,0,0],[16,16,4]],[[2,1,0],[16,8,0]],[[4,0,0],[8,8,2]],[[4,2,0],[8,4,0]],[[4,4,1],[8,0,0]]],"key":"A_DQD"},{"w":"DQQ","square":false,"p":[256,512,384,128,16],"cuts":[9398280,41905,153,5,5,1],"pairs":[[[16,16,4],[16,16,4]]],"key":"A_DQQ"},{"w":"QSS","square":false,"p":[6,4,1],"cuts":[9398280,83521,289,0,0,0],"pairs":[],"key":"A_QSS"},{"w":"QSD","square":false,"p":[10,8,2],"cuts":[9398280,83521,289,1,1,1],"pairs":[[[2,0,0],[5,4,1]]],"key":"A_QSD"},{"w":"QSQ","square":false,"p":[25,40,26,8,1],"cuts":[9398280,41905,1309,2,2,1],"pairs":[[[5,4,1],[5,4,1]]],"key":"A_QSQ"},{"w":"QDS","square":false,"p":[9,8,2],"cuts":[9398280,41905,0,0,0,0],"pairs":[],"key":"A_QDS"},{"w":"QDD","square":false,"p":[16,16,4],"cuts":[9398280,125426,1598,6,4,4],"pairs":[[[2,0,0],[8,8,2]],[[2,1,0],[8,4,0]],[[4,0,0],[4,4,1]],[[4,2,0],[4,2,0]]],"key":"A_QDD"},{"w":"QDQ","square":false,"p":[64,128,96,32,4],"cuts":[9398280,125426,3910,42,9,2],"pairs":[[[4,4,1],[16,16,4]],[[8,8,2],[8,8,2]]],"key":"A_QDQ"},{"w":"QQS","square":false,"p":[17,32,24,8,1],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"A_QQS"},{"w":"QQD","square":false,"p":[32,64,48,16,2],"cuts":[9398280,167042,3468,32,7,1],"pairs":[[[4,4,1],[8,8,2]]],"key":"A_QQD"},{"w":"QQQ","square":false,"p":[256,1024,1792,1792,1120,448,112,16,1],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"A_QQQ"},{"w":"S","square":true,"p":[5,4,1],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"W_S"},{"w":"D","square":true,"p":[8,8,2],"cuts":[9398280,83521,867,3,2,2],"pairs":[[[2,0,0],[4,4,1]],[[2,1,0],[4,2,0]]],"key":"W_D"},{"w":"Q","square":true,"p":[16,32,24,8,1],"cuts":[9398280,125426,2754,27,5,1],"pairs":[[[4,4,1],[4,4,1]]],"key":"W_Q"},{"w":"SS","square":true,"p":[6,4,1],"cuts":[9398280,83521,289,0,0,0],"pairs":[],"key":"W_SS"},{"w":"SD","square":true,"p":[10,8,2],"cuts":[9398280,83521,289,1,1,1],"pairs":[[[2,0,0],[5,4,1]]],"key":"W_SD"},{"w":"SQ","square":true,"p":[25,40,26,8,1],"cuts":[9398280,41905,1309,2,2,1],"pairs":[[[5,4,1],[5,4,1]]],"key":"W_SQ"},{"w":"DS","square":true,"p":[9,8,2],"cuts":[9398280,41905,0,0,0,0],"pairs":[],"key":"W_DS"},{"w":"DD","square":true,"p":[16,16,4],"cuts":[9398280,125426,1598,6,4,4],"pairs":[[[2,0,0],[8,8,2]],[[2,1,0],[8,4,0]],[[4,0,0],[4,4,1]],[[4,2,0],[4,2,0]]],"key":"W_DD"},{"w":"DQ","square":true,"p":[64,128,96,32,4],"cuts":[9398280,125426,3910,42,9,2],"pairs":[[[4,4,1],[16,16,4]],[[8,8,2],[8,8,2]]],"key":"W_DQ"},{"w":"QS","square":true,"p":[17,32,24,8,1],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"W_QS"},{"w":"QD","square":true,"p":[32,64,48,16,2],"cuts":[9398280,167042,3468,32,7,1],"pairs":[[[4,4,1],[8,8,2]]],"key":"W_QD"},{"w":"QQ","square":true,"p":[256,1024,1792,1792,1120,448,112,16,1],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"W_QQ"},{"w":"SSS","square":true,"p":[7,4,1],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"W_SSS"},{"w":"SSD","square":true,"p":[12,8,2],"cuts":[9398280,167042,867,1,1,1],"pairs":[[[2,0,0],[6,4,1]]],"key":"W_SSD"},{"w":"SSQ","square":true,"p":[36,48,28,8,1],"cuts":[9398280,208947,3332,6,4,1],"pairs":[[[6,4,1],[6,4,1]]],"key":"W_SSQ"},{"w":"SDS","square":true,"p":[11,8,2],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"W_SDS"},{"w":"SDD","square":true,"p":[20,16,4],"cuts":[9398280,167042,867,2,2,2],"pairs":[[[2,0,0],[10,8,2]],[[4,0,0],[5,4,1]]],"key":"W_SDD"},{"w":"SDQ","square":true,"p":[100,160,104,32,4],"cuts":[9398280,41905,2465,3,3,1],"pairs":[[[10,8,2],[10,8,2]]],"key":"W_SDQ"},{"w":"SQS","square":true,"p":[26,40,26,8,1],"cuts":[9398280,83521,289,1,0,0],"pairs":[],"key":"W_SQS"},{"w":"SQD","square":true,"p":[50,80,52,16,2],"cuts":[9398280,83521,2601,3,3,1],"pairs":[[[5,4,1],[10,8,2]]],"key":"W_SQD"},{"w":"SQQ","square":true,"p":[625,2000,2900,2480,1366,496,116,16,1],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"W_SQQ"},{"w":"DSS","square":true,"p":[10,8,2],"cuts":[9398280,83521,289,1,1,1],"pairs":[[[2,0,0],[5,4,1]]],"key":"W_DSS"},{"w":"DSD","square":true,"p":[18,16,4],"cuts":[9398280,167042,289,1,1,1],"pairs":[[[2,0,0],[9,8,2]]],"key":"W_DSD"},{"w":"DSQ","square":true,"p":[81,144,100,32,4],"cuts":[9398280,41905,2465,18,3,1],"pairs":[[[9,8,2],[9,8,2]]],"key":"W_DSQ"},{"w":"DDS","square":true,"p":[17,16,4],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"W_DDS"},{"w":"DDD","square":true,"p":[32,32,8],"cuts":[9398280,167042,2312,8,5,5],"pairs":[[[2,0,0],[16,16,4]],[[2,1,0],[16,8,0]],[[4,0,0],[8,8,2]],[[4,2,0],[8,4,0]],[[4,4,1],[8,0,0]]],"key":"W_DDD"},{"w":"DDQ","square":true,"p":[256,512,384,128,16],"cuts":[9398280,41905,153,5,5,1],"pairs":[[[16,16,4],[16,16,4]]],"key":"W_DDQ"},{"w":"DQS","square":true,"p":[65,128,96,32,4],"cuts":[9398280,83521,289,1,1,1],"pairs":[[[5,6,2],[13,10,2]]],"key":"W_DQS"},{"w":"DQD","square":true,"p":[128,256,192,64,8],"cuts":[9398280,83521,2601,34,7,1],"pairs":[[[8,8,2],[16,16,4]]],"key":"W_DQD"},{"w":"DQQ","square":true,"p":[4096,16384,28672,28672,17920,7168,1792,256,16],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"W_DQQ"},{"w":"QSS","square":true,"p":[18,32,24,8,1],"cuts":[9398280,167042,578,3,0,0],"pairs":[],"key":"W_QSS"},{"w":"QSD","square":true,"p":[34,64,48,16,2],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"W_QSD"},{"w":"QSQ","square":true,"p":[289,1088,1840,1808,1122,448,112,16,1],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"W_QSQ"},{"w":"QDS","square":true,"p":[33,64,48,16,2],"cuts":[9398280,83521,578,3,0,0],"pairs":[],"key":"W_QDS"},{"w":"QDD","square":true,"p":[64,128,96,32,4],"cuts":[9398280,125426,3910,42,9,2],"pairs":[[[4,4,1],[16,16,4]],[[8,8,2],[8,8,2]]],"key":"W_QDD"},{"w":"QDQ","square":true,"p":[1024,4096,7168,7168,4480,1792,448,64,4],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"W_QDQ"},{"w":"QQS","square":true,"p":[257,1024,1792,1792,1120,448,112,16,1],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"W_QQS"},{"w":"QQD","square":true,"p":[512,2048,3584,3584,2240,896,224,32,2],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"W_QQD"},{"w":"QQQ","square":true,"p":[65536,524288,1966080,4587520,7454720,8945664,8200192,5857280,3294720,1464320,512512,139776,29120,4480,480,32,1],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"W_QQQ"}],"table":[{"w":"SSS","square":false,"p":[5,1],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"A_SSS","route":"refuted","cut":0,"bad":{"r":2,"t":2,"value":5},"ref":"goal_A_SSS"},{"w":"SSD","square":false,"p":[8,2],"cuts":[9398280,83521,289,1,1,1],"pairs":[[[2,0,0],[4,1,0]]],"key":"A_SSD","route":"direct","piece":"A_SSD","cut":0,"bad":null,"ref":"goal_A_SSD"},{"w":"SSQ","square":false,"p":[16,8,1],"cuts":[9398280,125426,1020,1,1,1],"pairs":[[[4,1,0],[4,1,0]]],"key":"A_SSQ","route":"direct","piece":"A_SSQ","cut":0,"bad":null,"ref":"goal_A_SSQ"},{"w":"SDS","square":false,"p":[7,2],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"A_SDS","route":"refuted","cut":0,"bad":{"r":2,"t":2,"value":7},"ref":"goal_A_SDS"},{"w":"SDD","square":false,"p":[12,4],"cuts":[9398280,167042,578,2,2,2],"pairs":[[[2,0,0],[6,2,0]],[[3,1,0],[4,0,0]]],"key":"A_SDD","route":"direct","piece":"A_SDD","cut":0,"bad":null,"ref":"goal_A_SDD"},{"w":"SDQ","square":false,"p":[36,24,4],"cuts":[9398280,208947,1887,3,3,3],"pairs":[[[3,1,0],[12,4,0]],[[4,0,0],[9,6,1]],[[6,2,0],[6,2,0]]],"key":"A_SDQ","route":"direct","piece":"A_SDQ","cut":0,"bad":null,"ref":"goal_A_SDQ"},{"w":"SQS","square":false,"p":[10,6,1],"cuts":[9398280,83521,289,0,0,0],"pairs":[],"key":"A_SQS","route":"refuted","cut":0,"bad":{"r":3,"t":3,"value":17},"ref":"goal_A_SQS"},{"w":"SQD","square":false,"p":[18,12,2],"cuts":[9398280,167042,1156,2,2,2],"pairs":[[[2,0,0],[9,6,1]],[[3,1,0],[6,2,0]]],"key":"A_SQD","route":"direct","piece":"A_SQD","cut":0,"bad":null,"ref":"goal_A_SQD"},{"w":"SQQ","square":false,"p":[81,108,54,12,1],"cuts":[9398280,41905,1887,13,3,1],"pairs":[[[9,6,1],[9,6,1]]],"key":"A_SQQ","route":"direct","piece":"A_SQQ","cut":0,"bad":null,"ref":"goal_A_SQQ"},{"w":"DSS","square":false,"p":[6,2],"cuts":[9398280,83521,289,1,1,1],"pairs":[[[2,0,0],[3,1,0]]],"key":"A_DSS","route":"direct","piece":"A_DSS","cut":0,"bad":null,"ref":"goal_A_DSS"},{"w":"DSD","square":false,"p":[10,4],"cuts":[9398280,83521,289,1,1,1],"pairs":[[[2,0,0],[5,2,0]]],"key":"A_DSD","route":"direct","piece":"A_DSD","cut":0,"bad":null,"ref":"goal_A_DSD"},{"w":"DSQ","square":false,"p":[25,20,4],"cuts":[9398280,41905,731,1,1,1],"pairs":[[[5,2,0],[5,2,0]]],"key":"A_DSQ","route":"direct","piece":"A_DSQ","cut":0,"bad":null,"ref":"goal_A_DSQ"},{"w":"DDS","square":false,"p":[9,4],"cuts":[9398280,41905,0,0,0,0],"pairs":[],"key":"A_DDS","route":"refuted","cut":0,"bad":{"r":3,"t":3,"value":13},"ref":"goal_A_DDS"},{"w":"DDD","square":false,"p":[16,8],"cuts":[9398280,125426,1020,3,3,3],"pairs":[[[2,0,0],[8,4,0]],[[2,1,0],[8,0,0]],[[4,0,0],[4,2,0]]],"key":"A_DDD","route":"direct","piece":"A_DDD","cut":0,"bad":null,"ref":"goal_A_DDD"},{"w":"DDQ","square":false,"p":[64,64,16],"cuts":[9398280,125426,2754,11,5,5],"pairs":[[[4,0,0],[16,16,4]],[[4,2,0],[16,8,0]],[[4,4,1],[16,0,0]],[[8,0,0],[8,8,2]],[[8,4,0],[8,4,0]]],"key":"A_DDQ","route":"direct","piece":"A_DDQ","cut":0,"bad":null,"ref":"goal_A_DDQ"},{"w":"DQS","square":false,"p":[17,16,4],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"A_DQS","route":"refuted","cut":0,"bad":{"r":2,"t":2,"value":17},"ref":"goal_A_DQS"},{"w":"DQD","square":false,"p":[32,32,8],"cuts":[9398280,167042,2312,8,5,5],"pairs":[[[2,0,0],[16,16,4]],[[2,1,0],[16,8,0]],[[4,0,0],[8,8,2]],[[4,2,0],[8,4,0]],[[4,4,1],[8,0,0]]],"key":"A_DQD","route":"direct","piece":"A_DQD","cut":0,"bad":null,"ref":"goal_A_DQD"},{"w":"DQQ","square":false,"p":[256,512,384,128,16],"cuts":[9398280,41905,153,5,5,1],"pairs":[[[16,16,4],[16,16,4]]],"key":"A_DQQ","route":"direct","piece":"A_DQQ","cut":0,"bad":null,"ref":"goal_A_DQQ"},{"w":"QSS","square":false,"p":[6,4,1],"cuts":[9398280,83521,289,0,0,0],"pairs":[],"key":"A_QSS","route":"refuted","cut":0,"bad":{"r":3,"t":3,"value":11},"ref":"goal_A_QSS"},{"w":"QSD","square":false,"p":[10,8,2],"cuts":[9398280,83521,289,1,1,1],"pairs":[[[2,0,0],[5,4,1]]],"key":"A_QSD","route":"direct","piece":"A_QSD","cut":0,"bad":null,"ref":"goal_A_QSD"},{"w":"QSQ","square":false,"p":[25,40,26,8,1],"cuts":[9398280,41905,1309,2,2,1],"pairs":[[[5,4,1],[5,4,1]]],"key":"A_QSQ","route":"direct","piece":"A_QSQ","cut":0,"bad":null,"ref":"goal_A_QSQ"},{"w":"QDS","square":false,"p":[9,8,2],"cuts":[9398280,41905,0,0,0,0],"pairs":[],"key":"A_QDS","route":"refuted","cut":0,"bad":{"r":3,"t":3,"value":19},"ref":"goal_A_QDS"},{"w":"QDD","square":false,"p":[16,16,4],"cuts":[9398280,125426,1598,6,4,4],"pairs":[[[2,0,0],[8,8,2]],[[2,1,0],[8,4,0]],[[4,0,0],[4,4,1]],[[4,2,0],[4,2,0]]],"key":"A_QDD","route":"direct","piece":"A_QDD","cut":0,"bad":null,"ref":"goal_A_QDD"},{"w":"QDQ","square":false,"p":[64,128,96,32,4],"cuts":[9398280,125426,3910,42,9,2],"pairs":[[[4,4,1],[16,16,4]],[[8,8,2],[8,8,2]]],"key":"A_QDQ","route":"direct","piece":"A_QDQ","cut":0,"bad":null,"ref":"goal_A_QDQ"},{"w":"QQS","square":false,"p":[17,32,24,8,1],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"A_QQS","route":"refuted","cut":0,"bad":{"r":2,"t":2,"value":17},"ref":"goal_A_QQS"},{"w":"QQD","square":false,"p":[32,64,48,16,2],"cuts":[9398280,167042,3468,32,7,1],"pairs":[[[4,4,1],[8,8,2]]],"key":"A_QQD","route":"direct","piece":"A_QQD","cut":0,"bad":null,"ref":"goal_A_QQD"},{"w":"QQQ","square":false,"p":[256,1024,1792,1792,1120,448,112,16,1],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"A_QQQ","route":"cut","piece":"A_QQ","cut":1,"bad":null,"ref":"goal_A_QQQ"},{"w":"SSS","square":true,"p":[7,4,1],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"W_SSS","route":"refuted","cut":0,"bad":{"r":2,"t":4,"value":7},"ref":"goal_W_SSS"},{"w":"SSD","square":true,"p":[12,8,2],"cuts":[9398280,167042,867,1,1,1],"pairs":[[[2,0,0],[6,4,1]]],"key":"W_SSD","route":"direct","piece":"W_SSD","cut":0,"bad":null,"ref":"goal_W_SSD"},{"w":"SSQ","square":true,"p":[36,48,28,8,1],"cuts":[9398280,208947,3332,6,4,1],"pairs":[[[6,4,1],[6,4,1]]],"key":"W_SSQ","route":"direct","piece":"W_SSQ","cut":0,"bad":null,"ref":"goal_W_SSQ"},{"w":"SDS","square":true,"p":[11,8,2],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"W_SDS","route":"refuted","cut":0,"bad":{"r":2,"t":4,"value":11},"ref":"goal_W_SDS"},{"w":"SDD","square":true,"p":[20,16,4],"cuts":[9398280,167042,867,2,2,2],"pairs":[[[2,0,0],[10,8,2]],[[4,0,0],[5,4,1]]],"key":"W_SDD","route":"direct","piece":"W_SDD","cut":0,"bad":null,"ref":"goal_W_SDD"},{"w":"SDQ","square":true,"p":[100,160,104,32,4],"cuts":[9398280,41905,2465,3,3,1],"pairs":[[[10,8,2],[10,8,2]]],"key":"W_SDQ","route":"direct","piece":"W_SDQ","cut":0,"bad":null,"ref":"goal_W_SDQ"},{"w":"SQS","square":true,"p":[26,40,26,8,1],"cuts":[9398280,83521,289,1,0,0],"pairs":[],"key":"W_SQS","route":"refuted","cut":0,"bad":{"r":3,"t":9,"value":101},"ref":"goal_W_SQS"},{"w":"SQD","square":true,"p":[50,80,52,16,2],"cuts":[9398280,83521,2601,3,3,1],"pairs":[[[5,4,1],[10,8,2]]],"key":"W_SQD","route":"direct","piece":"W_SQD","cut":0,"bad":null,"ref":"goal_W_SQD"},{"w":"SQQ","square":true,"p":[625,2000,2900,2480,1366,496,116,16,1],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"W_SQQ","route":"cut","piece":"A_QQ","cut":1,"bad":null,"ref":"goal_W_SQQ"},{"w":"DSS","square":true,"p":[10,8,2],"cuts":[9398280,83521,289,1,1,1],"pairs":[[[2,0,0],[5,4,1]]],"key":"W_DSS","route":"direct","piece":"W_DSS","cut":0,"bad":null,"ref":"goal_W_DSS"},{"w":"DSD","square":true,"p":[18,16,4],"cuts":[9398280,167042,289,1,1,1],"pairs":[[[2,0,0],[9,8,2]]],"key":"W_DSD","route":"direct","piece":"W_DSD","cut":0,"bad":null,"ref":"goal_W_DSD"},{"w":"DSQ","square":true,"p":[81,144,100,32,4],"cuts":[9398280,41905,2465,18,3,1],"pairs":[[[9,8,2],[9,8,2]]],"key":"W_DSQ","route":"direct","piece":"W_DSQ","cut":0,"bad":null,"ref":"goal_W_DSQ"},{"w":"DDS","square":true,"p":[17,16,4],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"W_DDS","route":"refuted","cut":0,"bad":{"r":2,"t":4,"value":17},"ref":"goal_W_DDS"},{"w":"DDD","square":true,"p":[32,32,8],"cuts":[9398280,167042,2312,8,5,5],"pairs":[[[2,0,0],[16,16,4]],[[2,1,0],[16,8,0]],[[4,0,0],[8,8,2]],[[4,2,0],[8,4,0]],[[4,4,1],[8,0,0]]],"key":"W_DDD","route":"direct","piece":"W_DDD","cut":0,"bad":null,"ref":"goal_W_DDD"},{"w":"DDQ","square":true,"p":[256,512,384,128,16],"cuts":[9398280,41905,153,5,5,1],"pairs":[[[16,16,4],[16,16,4]]],"key":"W_DDQ","route":"direct","piece":"W_DDQ","cut":0,"bad":null,"ref":"goal_W_DDQ"},{"w":"DQS","square":true,"p":[65,128,96,32,4],"cuts":[9398280,83521,289,1,1,1],"pairs":[[[5,6,2],[13,10,2]]],"key":"W_DQS","route":"direct","piece":"W_DQS","cut":0,"bad":null,"ref":"goal_W_DQS"},{"w":"DQD","square":true,"p":[128,256,192,64,8],"cuts":[9398280,83521,2601,34,7,1],"pairs":[[[8,8,2],[16,16,4]]],"key":"W_DQD","route":"direct","piece":"W_DQD","cut":0,"bad":null,"ref":"goal_W_DQD"},{"w":"DQQ","square":true,"p":[4096,16384,28672,28672,17920,7168,1792,256,16],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"W_DQQ","route":"cut","piece":"A_QQ","cut":1,"bad":null,"ref":"goal_W_DQQ"},{"w":"QSS","square":true,"p":[18,32,24,8,1],"cuts":[9398280,167042,578,3,0,0],"pairs":[],"key":"W_QSS","route":"refuted","cut":0,"bad":{"r":3,"t":9,"value":83},"ref":"goal_W_QSS"},{"w":"QSD","square":true,"p":[34,64,48,16,2],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"W_QSD","route":"cut","piece":"A_SD","cut":1,"bad":null,"ref":"goal_W_QSD"},{"w":"QSQ","square":true,"p":[289,1088,1840,1808,1122,448,112,16,1],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"W_QSQ","route":"cut","piece":"A_SQ","cut":1,"bad":null,"ref":"goal_W_QSQ"},{"w":"QDS","square":true,"p":[33,64,48,16,2],"cuts":[9398280,83521,578,3,0,0],"pairs":[],"key":"W_QDS","route":"refuted","cut":0,"bad":{"r":3,"t":9,"value":163},"ref":"goal_W_QDS"},{"w":"QDD","square":true,"p":[64,128,96,32,4],"cuts":[9398280,125426,3910,42,9,2],"pairs":[[[4,4,1],[16,16,4]],[[8,8,2],[8,8,2]]],"key":"W_QDD","route":"direct","piece":"W_QDD","cut":0,"bad":null,"ref":"goal_W_QDD"},{"w":"QDQ","square":true,"p":[1024,4096,7168,7168,4480,1792,448,64,4],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"W_QDQ","route":"cut","piece":"A_DQ","cut":1,"bad":null,"ref":"goal_W_QDQ"},{"w":"QQS","square":true,"p":[257,1024,1792,1792,1120,448,112,16,1],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"W_QQS","route":"refuted","cut":0,"bad":{"r":2,"t":4,"value":257},"ref":"goal_W_QQS"},{"w":"QQD","square":true,"p":[512,2048,3584,3584,2240,896,224,32,2],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"W_QQD","route":"cut","piece":"A_QD","cut":1,"bad":null,"ref":"goal_W_QQD"},{"w":"QQQ","square":true,"p":[65536,524288,1966080,4587520,7454720,8945664,8200192,5857280,3294720,1464320,512512,139776,29120,4480,480,32,1],"cuts":[9398280,0,0,0,0,0],"pairs":[],"key":"W_QQQ","route":"cut","piece":"A_QQ","cut":1,"bad":null,"ref":"goal_W_QQQ"}]};
const $=s=>document.getElementById(s),ids=['domain','s1','s2','s3'];
const el=(tag,t)=>{const a=document.createElement(tag);a.textContent=t;return a};
const ops={S:'＋1',D:'2 倍',Q:'二乗'};
for(const id of ids.slice(1))for(const [s,n] of Object.entries(ops))$(id).add(new Option(s+' '+n,s));
for(let i=16;i>=2;i--)$('cap51').add(new Option(i,i));
let rec,part;
const pretty=p=>p.map((v,j)=>v?((v===1&&j)?'':v)+(j===2?'x²':j===1?'x':''):'').filter(Boolean).join(' + ');
const chain=(w,a)=>[a,...[...w].map(k=>a=Number(evaluate(k,a)))].join(' → ');
let cached;
async function source(){
 if(!$('detail51').open)return;
 const selected=rec,idx=$('which51').selectedIndex;
 $('note51').textContent='公開前に Lean 4.24.0 で検査した証明です。';
 try{
  const refs=rec.bad?[rec.ref]:['node_'+part.key+'_'+idx,...idx===0?[rec.ref]:[]];
  const file=await (cached??=fetch('Discovery.lean').then(r=>{if(!r.ok)throw Error();return r.text()}));
  if(rec!==selected||idx!==$('which51').selectedIndex)return;
  $('lean51').textContent=refs.map(k=>{const a=file.indexOf('theorem '+k+' '),b=file.indexOf('#print axioms '+k,a);if(a<0||b<0)throw Error();return file.slice(a,b).trim()}).join('\n\n');
 }catch{cached=null;$('lean51').textContent='読み込めません。配布用 ZIP 内の Discovery.lean をご覧ください。'}
}
function product(){
 if(part){
  let [u,v]=part.pairs[$('which51').selectedIndex];
  const f=a=>a.reduce((x,y)=>x+y,0);
  const hint=rec.cut?'最初の '+rec.cut+' 操作後の値を x + 2 と置きます。':rec.square?'t = (x + 2)² と置きます。':'t = x + 2 と置きます。';
  $('form51').textContent='('+pretty(u)+') × ('+pretty(v)+')';
  $('text51').textContent=hint+'どちらの因子も 2 以上です。'+(rec.cut?'残りの '+part.w+' に使える積です。':'例えば x = 1 では '+f(u)+' × '+f(v)+' = '+f(u)*f(v)+'。');
 }
 source()
}
function showStats(r,cap,recheck){
 const tooBig=(part||rec).p.length>5;
 const count=r.pairs.length;
 $('state51').textContent=(rec.cut?'区切った後の '+part.w+' を探索。':'')+(recheck?'ブラウザで再探索。':'公開時の結果。')+'上限 '+cap+' で '+count+' 組。'+(tooBig?'次数が 4 を超えるため対象外です。':!count?'この範囲に積がなくても、命題が偽とは限りません。':'係数を低次から照合した残りの組数です。');
 $('cuts51').replaceChildren(...r.cuts.map((n,i)=>{
   const a=el('div','');a.append(el('small',['比較前','定数項','1 次まで','2 次まで','3 次まで','4 次まで'][i]),el('b',tooBig&&i?'対象外':n.toLocaleString('ja-JP')));return a
 }));
}
function render(save=true){
 const key=$('domain').value+'_'+ids.slice(1).map(i=>$(i).value).join('');
 rec=db.table.find(a=>a.key===key);part=db.entries.find(a=>a.key===rec.piece);
 if(save){let u=new URL(location.href);u.searchParams.set('case',key);history.replaceState(null,'',u)}
 for(const b of $('pick51').children)b.setAttribute('aria-pressed',b.value===key);
 $('result51').dataset.mode=rec.route;
 $('head51').textContent=rec.w+'　'+({cut:'成立　途中で区切る',direct:'成立　積を発見',refuted:'反例あり　素数になる'})[rec.route];
 $('which51').replaceChildren();
 $('which51').disabled=!!rec.bad;
 if(rec.bad){
  $('form51').textContent=chain(rec.w,rec.bad.t);
  $('text51').textContent='t = '+rec.bad.t+' は入力条件を満たしますが、出力 '+rec.bad.value+' は素数です。';
  $('which51').add(new Option('該当なし',''))
 }else part.pairs.forEach((a,i)=>$('which51').add(new Option('第 '+(i+1)+' 組 ／ 全 '+part.pairs.length+' 組',i)));
 product();$('cap51').value='16';showStats(part||rec,16,false)
}
function select(key){$('domain').value=key[0];ids.slice(1).forEach((id,i)=>$(id).value=key[i+2]);render(false)}
for(const i of ids)$(i).onchange=()=>render();
$('pick51').onclick=e=>{if(e.target.value){select(e.target.value);render()}};
$('detail51').ontoggle=source;$('which51').onchange=product;
function rerun(){
 const a=part||rec,lim=+$('cap51').value;const r=scan([a.p],lim)[0];
 showStats(r,lim,true)
}
$('again51').onclick=()=>{$('cap51').value='16';rerun()};$('cap51').onchange=rerun;
const key=new URL(location.href).searchParams.get('case');select(db.table.some(a=>a.key===key)?key:'W_DQS');
})();
