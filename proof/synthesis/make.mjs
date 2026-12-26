import fs from 'node:fs';
import {discover,mul,check} from './discover.mjs';
export const expr=(w,t='t')=>[...w].reduce((v,c)=>'('+c+' '+v+')',t);
const raw=(w)=>[...w].reduce((v,c)=>c==='S'?'('+v+'+1)':c==='D'?'(2*'+v+')':'('+v+'*'+v+')','t.val');
const poly=([a,b,c])=>[a,...b?[b+'*x']:[],...c?[c+'*x*x']:[]].join(' + ');
export const signed=(s)=>s+'\n#print axioms '+s.split(' ')[1]+'\n';
export const pack=(l,lib='Kernel')=>'import '+lib+'\nnamespace ProofNodes\nset_option maxRecDepth 4096\nset_option maxHeartbeats 800000\n\n'+l.join('\n')+'\nend ProofNodes\n';
export const varT=s=>'(t : B)'+(s?' (ht : W t)':'');
export const lit=t=>'(⟨'+t+', by decide⟩ : B)';
export function refute(ref,w,s,bad){
 const {r,t,value}=bad,a=lit(t),y=expr(w,a);
 return signed('theorem '+ref+' : ¬ (∀ t : B, '+(s?'W t → ':'')+'C '+expr(w)+') := by\n  intro h\n  have hp : Prime '+y+'.val := primeCert '+value+' '+(Math.floor(Math.sqrt(value))-1)+' (by decide) (by decide) (by decide)\n  exact notComposite _ hp (h '+a+(s?' ⟨'+r+', by decide⟩':'')+')');
}
export function make(){
 const result=discover(),decls=[];
 const rows=['input,word,degree,matching_constant,matching_linear,matching_quadratic,matching_cubic,matching_all,status,cut,used,witness_t,output,theorem'];
 const solved=['key,left0,left1,left2,right0,right1,right2,theorem'];
 for(const e of result.entries){
  const {key,w,square}=e;
  for(const [i,[a,b]] of e.pairs.entries()){
   const ref='node_'+key+'_'+i;
   const c=mul(a,b);check(c.every((x,j)=>x===(e.p[j]||0))&&e.p.length<=5,'invalid product');
   solved.push([key,...a,...b,ref].join(','));
   decls.push(signed('theorem '+ref+' '+varT(square)+' : C '+expr(w)+' := by\n  obtain ⟨x,hx⟩ := '+(square?'squareCoordinates t ht':'coordinates t')+'\n  let d := '+poly(a)+'\n  let k := '+poly(b)+'\n  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)\n  change '+raw(w)+' = d*k\n  rw [hx]\n  dsimp [d,k]\n  grind only'));
  }
 }
 for(const e of result.table){
   const {w,square,bad,ref}=e;
   if(e.route==='none')continue;
   if(bad)decls.push(refute(ref,w,square,bad));
   else decls.push(signed('theorem '+ref+' '+varT(square).replace(e.cut?'(ht':'(unused','(_ht')+' : C '+expr(w)+' :=\n  node_'+e.piece+'_0 '+expr(w.slice(0,e.cut))+(square&&!e.cut?' ht':'')));
   rows.push([e.square?'square':'any',w,e.p.length-1,...e.cuts.slice(1).map(x=>e.p.length>5?'skip':x),e.route,e.cut,e.piece,bad?.t,bad?.value,ref].join(','));
 }
 fs.writeFileSync('Discovery.lean',pack(decls));fs.writeFileSync('goals.csv',rows.join('\n')+'\n');fs.writeFileSync('products.csv',solved.join('\n')+'\n');fs.writeFileSync('catalog.json',JSON.stringify(result)+'\n');return result;
}
