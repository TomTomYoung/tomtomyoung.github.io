import {residues} from './learn.mjs';
import {check} from './discover.mjs';
export function atCut(e,i){
 const m=e.ms[0],u=e.w.slice(0,i),v=e.w.slice(i);
 const f=residues(u,e.s,m).at(-1);
 const values=Array.from({length:m},(_,x)=>x);
 const suffix=values.map(x=>[...v].reduce((a,c)=>(c==='D'?2*a:c==='S'?a+1:a*a)%m,x));
 const b=values.filter(r=>suffix[r]===0);
 const choices=[];
 for(let mask=0;mask<2**m;mask++){
  const a=values.filter(r=>mask&(1<<r));
  const missing=f.find(r=>!a.includes(r));
  const wrong=a.find(r=>suffix[r]!==0);
  choices.push({a,missing,wrong,ok:missing===undefined&&wrong===undefined});
 }
 const count=choices.filter(x=>x.ok).length;
 check(f.every(x=>b.includes(x))&&count===2**(b.length-f.length),'invalid cut');
 return {m,u,v,f,b,suffix,choices,count};
}
export function cuts(rows){
 const out=['input,word,modulus,cut,reachable,sufficient,candidate,missing,wrong,accepted'];
 let positions=0,valid=0,unique=0,loss=0,optional=0;
 for(const e of rows.filter(e=>e.status==='mod'))for(let i=1;i<e.w.length;i++){
  const r=atCut(e,i);
  positions++;valid+=r.count;
  if(r.count===1)unique++;
  if(r.b.length<r.m)loss++;
  if(r.b.length>r.f.length)optional++;
  for(const x of r.choices)out.push([e.s?'square':'any',e.w,r.m,i,r.f.join('|'),r.b.join('|'),x.a.join('|'),x.missing,x.wrong,+x.ok].join(','));
 }
 return {counts:{positions,candidates:out.length-1,valid,unique,loss,optional},csv:out.join('\n')+'\n'};
}
