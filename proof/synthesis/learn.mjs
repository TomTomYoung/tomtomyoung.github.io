import {words,discover,evaluate,check} from './discover.mjs';
export const moduli=Array.from({length:11},(_,i)=>i+2);
export function residues(w,square,m){
 const unique=a=>[...new Set(a)].sort((x,y)=>x-y);
 let r=Array.from({length:m},(_,j)=>square?j*j%m:j);
 const list=[unique(r)];
 for(const op of w){
  r=unique(r.map(t=>(op==='S'?t+1:op==='Q'?t*t:2*t)%m));list.push(r)
 }
 return list;
}
export function modulus(w,sq){
 const v=evaluate(w,sq?4:2);
 return moduli.filter(m=>v>m&&residues(w,sq,m).at(-1).join()==='0')
}
export const signature=(w,s)=> (s?'W':'A')+'_'+w;
export function learn(entries){
 const list=[];
 for(const e of entries){
  const equal=e.pairs.findIndex(([a,b])=>a.join()===b.join());
  if(equal>=0)list.push({key:e.key,w:e.w,square:e.square,ref:'sq_'+e.key,eq:e.pairs[equal][0],i:equal})
 }
 return list;
}
export function match(w,s,entries,learned){
 const facts=Array.from({length:w.length+1},()=>null);
 if(s)facts[0]=[];
 for(let i=1;i<=w.length;i++){
  const options=[];
  for(const e of learned){
   const p=i-e.w.length;
   if(p<0||w.slice(p,i)!==e.w||e.square&&!facts[p])continue;
   options.push([...(e.square?facts[p]:[]),{at:p,key:e.key,ref:e.ref}])
  }
  facts[i]=options.sort((a,b)=>a.length-b.length)[0]??null;
 }
 let solutions=[];
 for(const e of entries){
  const p=w.length-e.w.length;
  if(!e.pairs.length||p<0||!w.endsWith(e.w)||e.square&&!facts[p])continue;
  solutions.push([...(e.square?facts[p]:[]),{at:p,key:e.key,ref:'node_'+e.key+'_0'}])
 }
 return solutions.sort((a,b)=>a.length-b.length)[0]??null;
}
function counterexample(w,s){
 for(let r=2;r<=20;r++){
  const t=s?r*r:r,v=evaluate(w,t);
  if(v>60000n)break;
  let p=2n;while(p*p<=v&&v%p)p++;
  if(p*p>v)return {t,r,value:Number(v)}
 }
 return null;
}
export function research(){
 const {entries}=discover(),learned=learn(entries);
 const run=(w,s)=>{
  let chain=match(w,s,entries,learned);
  const ms=modulus(w,s),bad=counterexample(w,s);
  check(!(bad&&(chain||ms.length)),'proof and counterexample');
  const status=chain?chain.length>1?'reuse':'direct':ms.length?'mod':bad?'bad':'open';
  return {w,s,key:signature(w,s),chain,ms,bad,status,ref:status==='open'?'':'test_'+signature(w,s)}
 };
 const rows=[4,5,6].flatMap(n=>words(n).flatMap(w=>[run(w,false),run(w,true)]));
 const counts=arr=>Object.fromEntries(['direct','reuse','mod','bad','open'].map(k=>[k,arr.filter(e=>e.status===k).length]));
 const stats=[4,5,6].map(n=>counts(rows.filter(e=>e.w.length===n)));
 const long=[4,5,6,7,8].flatMap(n=>words(n-1).filter(u=>!u.includes('S')).map(u=>{
  const w=u+'S';const a=run(w,false),b=run(w,true);
  return a.chain?a:b.chain?b:a.bad?a:b.bad?b:a
 }));
 return {learned,rows,stats,total:counts(rows),long}
}
