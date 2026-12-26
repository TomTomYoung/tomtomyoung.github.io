import fs from 'node:fs';
import {decl,lean,expr,triples,live,two,fmt,wrap} from './facts.mjs';
import {symbols,terms,traits,label,sub,mask,bit,least,sqrt} from './search.mjs';
import {ensure} from './core.mjs';
// Track a proof with the expression it describes. A fact at i is never read as a fact at i+1.
export function trace(w,start){
 const rows=[{node:0,w:'',facts:start?{W:'hW0'}:{}}];
 for(const op of w){
   const {facts:f,w:u,node:i}=rows.at(-1),next={};
   if(op==='D'){
     if(f.W)next.Twice='shift ('+f.W+')';
     if(f.Twice)next.W='twiceSquare ('+f.Twice+')';
   }
   if(op==='Q'){
     next.W='r25 '+expr(u);
     if(f.Twice)next.Fourth='remember ('+f.Twice+')';
   }
   if(op==='S'&&f.Fourth)next.C='splitFactors ('+f.Fourth+')';
   rows.push({node:i+1,w:u+op,facts:next});
 }
 return rows;
}
export function longWords(d){return d?longWords(d-1).flatMap(w=>[w+'D',w+'Q']):['']}
export function history(){
 const items=[],out=[],long=[];
 function add(w,p,q,kind,proof){
  const c=w+q,m=mask(p),ref='memory_'+c+'_'+fmt(m);
  const line=decl(ref,m,w,q).replace('(n t : B)','('+('GHMX'.includes(q)?'n':'_n')+' t : B)');
  out.push(lean(line+'\n'+proof));
  items.push({c,m,ref,kind,file:'Memory'});
 }
 // Enumerate both premise sets fixing t, and possibly n, exactly.
 for(const p of ['RE','GRE'])for(const w of triples){
   const v=[...w].reduce((x,o)=>terms(x)[o],2n);
   for(const q of label(traits(v)(2n))){
     const m=mask(p);
     if(!live.some(j=>sub(m,j)&&!(two.end(j,w)&bit(q))))continue;
     if(items.some(i=>i.c===w+q&&sub(i.m,m)))continue;
     if('GHMX'.includes(q)&&p==='RE')continue;
     let a=['  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)'];
     if(p==='GRE'){
       a.push('  have en : n = ⟨2, by decide⟩ := by','    have h : n.val ≤ t.val := hG0','    have := n.property','    apply Subtype.ext','    change n.val = 2','    rw [et] at h','    change n.val ≤ 2 at h','    omega','  rw [en, et]');
     }else a.push('  rw [et]');
     if(q==='G')a.push('  unfold G; decide');
     else if(q==='M')a.push('  intro d hd le','  change d ≤ 2 at le','  have : d = 2 := by omega','  rw [this]; decide');
     else if(q==='W')a.push('  exact ⟨'+sqrt(v)+', by decide⟩');
     else if(q==='C')a.push('  exact ⟨'+least(v)+', by decide, by decide, by decide⟩');
     else if(q==='R')a.push('  exact primeCert '+v+' '+(sqrt(v)-1n)+' (by decide) (by decide) (by decide)');
     else throw Error(w+q);
     add(w,p,q,'fixed',a.join('\n'));
   }
 }
 for(const w of triples){
   if(/^Q+P$/.test(w))add(w,'GR','G','back','  rw [leastSquare, leastSquare, primeFix hR0]\n  exact hG0');
   for(const p of ['', 'W']){
    const end=trace(w,!!p).at(-1).facts;
    if(end.C){add(w,p,'C','factor','  exact '+end.C);break}
   }
 }
 for(const rule of [...items]){
  const m=mask('MR'),w=rule.c.slice(0,3),q=rule.c[3];
  if(!sub(rule.m,two.end(m,''))||two.end(m,w)&bit(q)||items.some(i=>i.c===rule.c&&sub(i.m,m)))continue;
  const args=[...label(rule.m)].map(p=>({G:'(law_IG_M n t hM0)',R:'hR0',E:'(law_IE_M n t hM0)'})[p]);
  const ref='memory_'+rule.c+'_MR';
  out.push(lean(decl(ref,m,w,q)+'\n  exact '+rule.ref+' n t '+args.join(' ')));
  items.push({c:rule.c,m,ref,kind:rule.kind,file:'Memory'});
 }
 for(let len=4;len<=8;len++)for(const u of longWords(len-1)){
   const w=u+'S';let row={w,pre:null,ref:''};
   for(const p of ['','W']){
     const proof=trace(w,!!p).at(-1).facts.C;
     if(!proof)continue;
     row.pre=p;row.ref='chain_'+w+'_'+(p||'nil');
     out.push(lean('theorem '+row.ref+' (t : B)'+(p?' (hW0 : W t)':'')+' : C '+expr(w)+' := by\n  exact '+proof));break;
   }
   long.push(row);
 }
 fs.writeFileSync('Memory.lean',wrap(out).replace('import Base','import Relations'));
 return {items,long};
}
