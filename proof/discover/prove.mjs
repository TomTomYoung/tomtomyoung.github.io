import {terms,sqrt,least,symbols,label,id,refID,bit,sub} from './search.mjs';
import fs from 'node:fs';
const bridge=fs.readFileSync(new URL('bridge.txt',import.meta.url),'utf8').trimEnd();
const out=(op,t='t')=>op==='='?t:'('+op+' '+t+')';
export const prop=(p,t='t',n='n')=>p+('GHMX'.includes(p)?' '+n:'')+' '+t;
const bind=m=>[...label(m)].map(p=>' (h'+p+' : '+prop(p)+')').join('');
// Forward proof terms for prior facts. The prover never reads the reference table.
// A single tactic from bridge.txt attempts the residual arithmetic obligations.
function close(f){
  const add=(q,pre,make)=>{if(!f[q]&&[...pre].every(p=>f[p]))f[q]='('+make(...[...pre].map(p=>f[p]))+')'};
  for(let i=0;i<6;i++){
    add('H','X',x=>'noneLarge '+x);
    add('G','H',h=>'r09 '+h);
    add('G','M',m=>'allLarge '+m);
    add('X','HR',(h,r)=>'primeAbove '+h+' '+r);
    add('E','M',m=>'r18 '+m);
    add('O','X',x=>'r23 '+x);
    add('O','RH',(r,h)=>'r24 '+r+' '+h);
    add('C','W',w=>'r26 '+w);
    add('C','EH',(e,h)=>'r27 '+e+' '+h);
    add('B','O',o=>'oddBig '+o);
    add('B','C',c=>'compBig '+c);
    add('B','H',h=>'highBig '+h);
    add('C','EB',(e,b)=>'evenBig '+e+' '+b);
    add('H','MB',(m,b)=>'mStrict '+m+' '+b);
    add('T','RE',(r,e)=>'onlyTwo '+r+' '+e);
    add('N','GT',(g,t)=>'show n.val = 2 from by have h : n.val ≤ _ := '+g+'; have := n.property; have := '+t+'; omega');
    add('M','NT',(n,t)=>'twoAll '+n+' '+t);
  }
  return f;
}
function body(c,m){
  const [op,q]=c;
  const f=close(Object.fromEntries([...label(m)].map(p=>[p,'h'+p])));
  const b={};
  if(op==='=')Object.assign(b,f);
  if(op==='S'){
    if(f.G)b.H='(r02 '+f.G+')';
    if(f.E)b.O='(r19 '+f.E+')';
    if(f.O)b.E='(r20 '+f.O+')';
    b.B='(show 2 < (S t).val from Nat.lt_succ_of_le t.property)';
  }
  if(op==='D'){
    if(f.G)b.H='(r03 '+f.G+')';
    if(f.M)b.M='(r12 '+f.M+')';
    b.E='(r17 t)';b.C='(r28 t)';
    if(f.T)b.W='(show W (D t) from ⟨2, by change 2 * t.val = 2*2; rw ['+f.T+']⟩)';
  }
  if(op==='Q'){
    if(f.G)b.H='(r04 '+f.G+')';
    if(f.M)b.M='(r13 '+f.M+')';
    if(f.E)b.E='(r21 '+f.E+')';
    if(f.O)b.O='(r22 '+f.O+')';
    b.W='(r25 t)';
  }
  if(op==='F'||op==='L'){
    const i=op==='F',mult=i?'(factAll t)':'(lcmAll t)';
    if(f.G){
      b.G='('+(i?'r05 ':'r06 ')+f.G+')';
      b.M='('+(i?'r10 ':'r11 ')+f.G+')';
    }
    if(f.H)b.H='('+(i?'r07 ':'r08 ')+f.H+')';
    b.E='(r18 '+mult+')';
    if(f.B){
      const big='(Nat.lt_of_lt_of_le '+f.B+' (show t.val ≤ '+out(op)+'.val from allLarge '+mult+'))';
      b.B=big;
      if(f.G&&!b.H)b.H='(show H n '+out(op)+' from Nat.lt_of_le_of_lt '+f.G+' (mStrict '+mult+' '+big+'))';
    }
  }
  if('SFL'.includes(op)&&f.T){
    const expr={S:'t.val+1',F:'fact t.val',L:'common t.val'}[op];
    b.R='(primeSmall '+out(op)+' (by change '+expr+' ≤ 5; rw ['+f.T+']; decide) (by change '+expr+' ≠ 4; rw ['+f.T+']; decide))';
  }
  if(op==='P'){
    b.R='(r16 t)';
    if(f.E)b.E='(show E (P t) from by unfold E; rw [leastEven '+f.E+'])';
    if(f.O)b.O='(leastOdd '+f.O+')';
    if(f.R)for(const p of symbols)if(f[p]&&!b[p])b[p]='(show '+prop(p,out(op))+' from by rw [primeFix '+f.R+']; exact '+f[p]+')';
  }
  const val=close(b)[q];
  if(val)return '  exact '+val;
  const extra=['M','X'].filter(p=>f[p]!==undefined&&!label(m).includes(p)).map(p=>'  have h'+p+' : '+prop(p)+' := '+f[p]+'\n').join('');
  return extra+bridge;
}
const lit=x=>'⟨'+x+', by decide⟩';
const trivial='(by decide)';
function yes(p,n,t){
  const value=BigInt(t);
  if('GHEO'.includes(p))return '(by unfold '+p+'; decide)';
  if(p==='R')return '(primeSmall '+lit(t)+' '+trivial+' '+trivial+')';
  if(p==='C')return '⟨'+least(value)+', by decide, by decide, by decide⟩';
  if(p==='W')return '⟨'+sqrt(value)+', by decide⟩';
  if('MX'.includes(p)){
    const cases=Array.from({length:n-1},(_,i)=>'d = '+(i+2));
    return '(by intro d a b; change d ≤ '+n+' at b; have z : '+cases.join(' ∨ ')+' := (by omega); rcases z with '+cases.map(()=>'rfl').join(' | ')+' <;> decide)';
  }
  throw Error(p);
}
function no(p,n,v,q){
  if('GHEO'.includes(p))return 'by unfold '+p+'; decide';
  if(p==='C')return 'fun h => incompatible (primeSmall '+q+' (by decide) (by decide)) h';
  if(p==='R')return 'fun h => incompatible h (show C '+q+' from '+yes('C',n,v)+')';
  if(p==='W')return 'nonsquare '+q+' '+sqrt(v)+' (by decide) (by decide)';
  let d=2n;while(d<=n&&(v%d===0n)===(p==='M'))d++;
  if(d>n)throw Error('bad witness');
  return p==='M'?'fun h => (by decide : ¬ ('+d+' : Nat) ∣ '+v+') (h '+d+' (by decide) (by decide))':
                  'fun h => h '+d+' (by decide) (by decide) (by decide)';
}
function voidBody(m){
  const f=close(Object.fromEntries([...label(m)].map(p=>[p,'h'+p])));
  if(f.C&&f.R)return '  exact incompatible '+f.R+' '+f.C;
  if(f.E&&f.O)return '  have e : t.val % 2 = 0 := '+f.E+'\n  have o : t.val % 2 = 1 := '+f.O+'\n  omega';
  throw Error('No refutation of '+label(m));
}
export function compile(a){
  const list=[],inputs=new Map();
  function decl(name,stmt){if(stmt.startsWith('(n t : B)')&&!/\bn\b/.test(stmt.slice(9)))stmt='(_n t : B)'+stmt.slice(9);list.push({name,text:'theorem '+name+' '+stmt+'\n#print axioms '+name})}
  for(const m of a.vac)decl('void_'+label(m),'(n t : B)'+bind(m)+' : False := by\n'+voidBody(m));
  function use({m,n,t}){
    return [...label(m)].map(p=>{
      const name='at_'+p+'_'+n+'_'+t;
      if(!inputs.has(name)){
        inputs.set(name,true);
        decl(name,': '+prop(p,lit(t),lit(n))+' := '+yes(p,n,t));
      } return name;
    });
  }
  for(const s of a.supported){
    const type=[...label(s.m)].map(p=>prop(p)).join(' ∧ ');
    decl('live_'+label(s.m),': ∃ n t : B, '+type+' :=\n  ⟨'+[lit(s.n),lit(s.t),...use(s)].join(', ')+'⟩');
  }
  for(const [c,{good,bad}] of Object.entries(a.columns)){
    const [op,q]=c;
    for(const m of good)decl(id(c,m),'(n t : B)'+bind(m)+' : '+prop(q,out(op))+' := by\n'+body(c,m));
    for(const s of bad){
      const pre=use(s),v=terms(s.t)[op],n=lit(s.n),t=lit(s.t),result=out(op,t);
      const claim=[...[...label(s.m)].map(p=>prop(p)),prop(q,out(op))].join(' → ');
      decl(refID(c,s.m),': ¬ (∀ n t : B, '+claim+') := by\n  intro f\n  have fail : ¬ '+prop(q,result,n)+' := '+no(q,s.n,v,result)+'\n  exact fail (f '+[n,t,...pre].join(' ')+')');
    }
  }
  return list;
}
export function join(base,list){
 return base+'\nnamespace ProofNodes\nset_option linter.unusedSimpArgs false\n\n'+list.map(x=>x.text).join('\n\n')+'\n\nend ProofNodes\n';
}
