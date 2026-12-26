import {pairs,allowed,engine,profile,ensure} from './core.mjs';
import {bit,sub,label,mask,symbols,terms,traits,minimal,maximal} from './search.mjs';
import {expr} from './CompareGen.mjs';
export function extend(r){
 const base=r.base.map(i=>r.full[i-1]),e=engine(base),ok=allowed(r);
 const proposed=[];
 // A prime even input fixes t = 2. With G this also fixes n = 2.
 // Generate every two-step projection at the fixed value. Use only
 // n-independent conclusions unless both variables are fixed.
 function add(w,p,q,kind){
   const m=mask(p),b=bit(q);if(e.end(m,w)&b)return;
   if(proposed.some(z=>z.w===w&&z.q===q&&sub(z.m,m)))return;
   proposed.push({i:130+proposed.length,w,q,m,b,kind,name:'add_'+w+q+'_'+(p||'nil')});
 }
 for(const pre of ['RE','GRE'])for(const w of pairs){
   const y=terms(terms(2)[w[0]])[w[1]];
   for(const q of label(traits(y)(2n)))if(!'GHMX'.includes(q)||pre==='GRE')add(w,pre,q,'two');
 }
 // Templates for information lost at an intermediate node.
 for(const w of pairs){
   if(w[0]==='S'&&'FL'.includes(w[1]))add(w,'','C','above2');
   if(w==='DD')add(w,'W','W','scale');
   if(w==='QP')add(w,'GR','G','equal');
 }
 let extra=proposed;
 for(const x of proposed){
   const test=extra.filter(y=>x!==y);
   if(engine([...base,...test]).proves(x))extra=test;
 }
 const run=engine([...base,...extra]);
 ensure(proposed.every(v=>run.proves(v)),'extra rule lost');
 const improved=profile([...base,...extra],ok);
 const list=[];
 for(const w of pairs)for(const q of symbols){
  const before=r.columns[w+q],change=ok.filter(m=>!before.some(k=>sub(k,m))&&run.end(m,w)&bit(q));
  for(const m of minimal(change)){
   const steps=run.proof(m,w,q);
   list.push({m,w,q,ref:'new_'+w+q+'_'+(label(m)||'nil'),steps});
  }
 }
 return {proposed,extra,improved,list};
}
import {proof} from './Make.mjs';
import fs from 'node:fs';
function textOf(rule){
 const {w,m,q,kind}=rule;
 if(kind==='two'){
   const e=expr(w);
   const k=[
    '  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)'
   ];
   if(q==='R'||q==='W'){
     k.push('  rw [et]',q==='W'?'  exact ⟨2, by decide⟩':'  exact primeSmall _ (by decide) (by decide)');
   }else{
    k.push('  have hn : n.val = 2 := by','    have h : n.val ≤ t.val := hG0','    have := n.property','    have := onlyTwo hR0 hE0','    omega');
    if(q==='G')k.push('  unfold G','  rw [hn, et]','  decide');
    else if(q==='M')k.push('  intro d hd le','  have h : d = 2 := by omega','  rw [h, et]','  decide');
    else throw Error(rule.name);
   }
   return k.join('\n');
 }
 if(kind==='above2'){
  const b=w[1]==='F'?'factAll':'lcmAll';
  return '  have h := '+b+' (S t)\n  have ge : (S t).val ≤ '+expr(w)+'.val := allLarge h\n  exact evenBig (r18 h) (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le t.property) ge)';
 }
 if(kind==='scale')return '  obtain ⟨a, ha⟩ := hW0\n  refine ⟨2*a, ?_⟩\n  change 2 * (2 * t.val) = (2*a)*(2*a)\n  rw [ha]\n  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]';
 if(kind==='equal')return '  rw [leastSquare, primeFix hR0]\n  exact hG0';
 throw Error(kind);
}
export function extraBuild(ctx){
 const {core,wrap,printed,decl,report:r}=ctx,z=extend(r);
 const base=r.base.map(i=>r.full[i-1]),l=[...base,...z.extra],e=engine(l);
 const origin=z.proposed.map(x=>{
   const v=decl(x.name,x.m,x.w,x.q).replace('(n t : B)','('+('GHMX'.includes(x.q)?'n':'_n')+' t : B)');
   return printed(v+'\n'+textOf(x));
 });
 for(const x of z.list){
  const k=proof(e,x.m,x.w,x.q,l);
  origin.push(printed(decl(x.ref,x.m,x.w,x.q)+'\n'+k.body));
 }
 fs.writeFileSync('Extra.lean',wrap(core+'\n'+fs.readFileSync('Consequences.lean','utf8'),origin));
 return z;
}
