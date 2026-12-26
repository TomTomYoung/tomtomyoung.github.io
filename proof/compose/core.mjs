// All rule and goal operations are written in input-to-output order.
import {bit,mask,sub,label,sets,symbols,ops,minimal} from './search.mjs';
export const letters=ops.slice(1);
export const pairs=[...letters].flatMap(x=>[...letters].map(y=>x+y));
export const words=['',...letters,...pairs];
export const ensure=(x,msg)=>{if(!x)throw Error(msg)};
export function readRules(a){
 const rules=[];
 for(const [c,v] of Object.entries(a.columns))for(const m of v.good){
   const [op,q]=c;
   if(op==='='&&m&bit(q))continue;
   rules.push({i:rules.length+1,w:op==='='?'':op,q,m,b:bit(q),name:'law_'+(op==='='?'I':op)+q+'_'+(label(m)||'nil')});
 }
 return rules;
}
// Prefix d has its own set of known facts. No rule may read a future fact.
export function engine(list){
 const groups=new Map(words.map(w=>[w,list.filter(r=>r.w===w)]));
 const rules=groups.get('');
 function fix(v){
   let z;do{z=v;for(const r of rules)if(sub(r.m,v))v|=r.b}while(v!==z);
   return v;
 }
 function project(key,input){
   let v=0;for(const r of groups.get(key))if(sub(r.m,input))v|=r.b;
   return v;
 }
 function forward(m,w){
   const v=[fix(m)];
   for(let i=1;i<=w.length;i++){
     let b=project(w[i-1],v[i-1]);
     if(i>=2)b|=project(w.slice(i-2,i),v[i-2]);
     v.push(fix(b));
   }
   return v;
 }
 const end=(m,w)=>forward(m,w).at(-1);
 const proves=r=>!!(end(r.m,r.w)&r.b);
 function proof(m,w,q){
   const map=new Map([...label(m)].map(p=>[p+'0',null]));
   for(let d=0;d<=w.length;d++){
     let added;
     do{
       added=false;
       for(const r of list){
         const pos=d-r.w.length;
         if(pos<0||w.slice(pos,d)!==r.w||map.has(r.q+d))continue;
         const req=[...label(r.m)].map(p=>p+pos);
         if(req.every(k=>map.has(k))){map.set(r.q+d,{key:r.q+d,i:r.i,pos,req});added=true}
       }
     }while(added);
   }
   const steps=[],seen=new Set();
   function visit(key){
     if(seen.has(key))return;
     ensure(map.has(key),'unproved '+key+' '+w);
     const s=map.get(key);
     if(s){s.req.forEach(visit);steps.push(s)}
     seen.add(key);
   }
   visit(q+w.length);return steps;
 }
 return {forward,end,proves,proof};
}
const without=(arr,drop)=>arr.filter(x=>!drop.includes(x));
export function minimize(full){
 const must=full.filter(r=>!engine(without(full,[r])).proves(r));
 const basic=engine(must),gap=full.filter(r=>!basic.proves(r));
 const alts=gap.map(r=>gap.filter(t=>engine([...must,t]).proves(r)));
 // A set is a lower-bound obligation only when even all outside rules fail.
 const required=alts.filter((s,i)=>!engine(without(full,s)).proves(gap[i]));
 const distinct=required.filter((s,i)=>required.findIndex(t=>s.length===t.length&&s.every(x=>t.includes(x)))===i);
 const choices=distinct.filter(s=>!distinct.some(t=>t.length<s.length&&t.every(x=>s.includes(x))));
 const disjoint=[...must.map(r=>[r]),...choices];
 ensure(new Set(disjoint.flat()).size===disjoint.flat().length,'overlap');
 const cuts=disjoint.map(s=>{
   const outside=engine(without(full,s)),goal=s.find(r=>!outside.proves(r));
   ensure(goal,'no lower-bound witness');return {group:s.map(r=>r.i),target:goal.i,values:outside.forward(goal.m,goal.w)};
 });
 const all=choices.reduce((z,s)=>z.flatMap(v=>s.map(r=>[...v,r])),[must]).map(v=>v.toSorted((a,b)=>a.i-b.i));
 const bases=all.filter(s=>{const e=engine(s);return full.every(r=>e.proves(r))});
 ensure(bases.length&&bases[0].length===cuts.length,'no matching upper bound');
 return {must,choices,cuts,bases,gap};
}
export function compareClosure(full,bases){
 const count={profiles:0,comparisons:0};
 const init=engine(full),arr=bases.map(engine);
 for(const m of sets)for(const w of words){
   const expected=init.end(m,w);count.profiles++;
   for(const e of arr){ensure(e.end(m,w)===expected,'closure changed');count.comparisons++}
 }
 return count;
}
export function profile(mini,valid){
 const e=engine(mini),columns={},count={};
 for(const w of pairs){
   const result=valid.map(m=>e.end(m,w));
   for(const q of symbols){
     const kept=valid.filter((m,i)=>result[i]&bit(q));
     const pre=minimal(kept);
     columns[w+q]=pre;
     count[w]=(count[w]??0)+kept.length;
   }
 }
 return {columns,count};
}
export const allowed=a=>sets.filter(m=>!a.vac.some(k=>sub(k,m)));
export function groupInputs(mini,valid){
 const map=new Map(),e=engine(mini);
 for(const m of valid){const k=e.end(m,'');if(!map.has(k))map.set(k,[]);map.get(k).push(m)}
 return [...map].map(([k,members])=>({k,members,minimal:minimal(members)}));
}
