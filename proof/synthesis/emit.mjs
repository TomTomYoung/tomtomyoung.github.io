import fs from 'node:fs';
import {expr,signed,pack,varT,refute} from './make.mjs';
import {check,evaluate} from './discover.mjs';
import {research,residues} from './learn.mjs';
const poly=([a,b,c])=>[a,...b?[b+'*x']:[],...c?[c+'*x*x']:[]].join(' + ');
const raw=(w)=>[...w].reduce((v,c)=>c==='S'?'('+v+'+1)':c==='D'?'(2*'+v+')':'('+v+'*'+v+')','t.val');
const action={D:'.twice',S:'.inc',Q:'.sq'};
const list=a=>'['+a.join(',')+']';
const show=w=>list([...w].map(a=>action[a]));
function squares(learned){
 return learned.map(({ref,w,square,eq})=>signed('theorem '+ref+' '+varT(square)+' : W '+expr(w)+' := by\n  obtain ⟨x,hx⟩ := '+(square?'squareCoordinates t ht':'coordinates t')+'\n  refine ⟨'+poly(eq)+',?_⟩\n  change '+raw(w)+' = _\n  rw [hx]\n  grind only'));
}
function gen(e){
 const {ref,w,s,status,bad,chain,ms}=e;
 if(bad)return refute(ref,w,s,bad);
 let body=[],need=s;
 if(status==='mod'){
   const v=s?'Q'+w:w,a=s?'a':'t',m=ms[0],rs=residues(v,false,m);
   check(m<evaluate(w,2),'insufficient lower bound');
   if(s)body.push('  obtain ⟨a,rfl⟩ := fromSquare t ht');
   body.push('  have h0 := firstOK '+m+' (by decide) '+a);
   for(let j=1;j<=v.length;j++){
    body.push('  have h'+j+' := move '+action[v[j-1]]+' '+list(rs[j])+' h'+(j-1)+' (by decide)');
   }
   body.push('  exact finish '+show(v)+' '+a+' '+m+' (by decide) (by decide) h'+v.length);
 }else{
   need=chain[0].key[0]==='W';let last='ht';
   for(let i=0;i<chain.length;i++){
    const node=chain[i],p=expr(w.slice(0,node.at));
    const term=node.ref+' '+p+(node.key[0]==='W'?' '+last:'');
    last='h'+i;
    if(i+1<chain.length)body.push('  have '+last+' := '+term);
    else body.push('  exact '+term);
   }
 }
 return signed('theorem '+ref+' '+(need?varT(s):varT(s).replace('(ht','(_ht'))+' : C '+expr(w)+' := by\n'+body.join('\n'));
}
export function emit(){
 const r=research();
 fs.writeFileSync('Squares.lean',pack(squares(r.learned),'Discovery'));
 const entries=[...r.rows,...r.long.filter(e=>e.w.length>6)];
 const files={};
 for(const e of entries){
  if(!e.ref)continue;
  const f=e.status==='mod'?'Residues':e.status==='bad'?'Negative'+e.w[0]:'Replay'+e.w[0];
  e.file=f;(files[f]??=[]).push(gen(e));
 }
 const index=new Map(r.rows.map(e=>[e.key,e]));
 for(const e of r.long)if(e.w.length<=6){const t=index.get(e.key);check(t.ref===e.ref,'long reference');e.file=t.file}
 for(const [f,ls] of Object.entries(files))fs.writeFileSync(f+'.lean',pack(ls,f==='Residues'?'Remainder':f.startsWith('Negative')?'Kernel':'Squares'));
 const csv=arr=>['input,word,verdict,proof_chain,used_modulus,all_moduli_in_range,t,counterexample_output,lean,theorem',...arr.map(e=>[e.s?'square':'any',e.w,e.status,e.chain?.map(a=>a.key+'@'+a.at).join('|'),e.status==='mod'?e.ms[0]:'',e.ms.join('|'),e.bad?.t,e.bad?.value,e.file?e.file+'.lean':'',e.ref].join(','))].join('\n')+'\n';
 fs.writeFileSync('scope.csv',csv(r.rows));fs.writeFileSync('pending.csv',csv(r.rows.filter(e=>!e.ref)));
 fs.writeFileSync('previous.csv',csv(r.long));
 const squareData=['input,word,c0,c1,c2,theorem',...r.learned.map(e=>[e.square?'square':'any',e.w,...e.eq,e.ref].join(','))];fs.writeFileSync('square-nodes.csv',squareData.join('\n')+'\n');
 fs.writeFileSync('research.json',JSON.stringify(r)+'\n');
 return {r,files:Object.keys(files)};
}
