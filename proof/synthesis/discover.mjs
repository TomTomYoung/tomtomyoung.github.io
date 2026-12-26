// Coefficients are in ascending degree, padded up to degree 4 in the product.
export const words=k=>k===0?['']:words(k-1).flatMap(w=>[...'SDQ'].map(c=>w+c));
export function mul(a,b){
 const c=Array(a.length+b.length-1).fill(0);
 for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];
 return c;
}
export function polynomial(w,square){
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
export const evaluate=(w,t)=>[...w].reduce((a,c)=>c==='Q'?a*a:c==='D'?2n*a:a+1n,BigInt(t));
export const check=(b,m)=>{if(!b)throw Error(m)};
function prime(n){
 if(n<2n||n>60000n)return false;
 for(let i=2n;i*i<=n;i++)if(n%i===0n)return false;
 return true;
}
export function witness(w,square){
 for(let r=2;r<=12;r++){
  const t=square?r*r:r,v=evaluate(w,t);
  if(prime(v))return {r,t,value:Number(v)};
 }
 return null;
}
export function candidates(cap=16){
 check(Number.isInteger(cap)&&cap>=2&&cap<=16,'cap');
 const list=[];
 for(let a=2;a<=cap;a++)for(let b=0;b<=cap;b++)for(let c=0;c<=cap;c++)list.push([a,b,c]);
 return list;
}
// Enumerate every unordered pair once. Only the requested product signatures
// are retained. No known identity or previously discovered proof is input.
export function scan(targets,cap=16){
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
export function discover(){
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
