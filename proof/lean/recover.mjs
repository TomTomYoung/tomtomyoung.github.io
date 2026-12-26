// Hide one rule. Find a missing premise on the two branches. Search over
// conjunctions of properties already provable on both inputs. No r14 proof
// is available to grind. Restore the rule only after Lean accepts the lemmas.
import fs from 'node:fs';
import vm from 'node:vm';
import {file, primeFile} from './translate.mjs';
const get=name=>fs.readFileSync(name,'utf8');
const save=(name,s)=>fs.writeFileSync(name,s);
export function rediscover(checkLean){
  const raw=get('prover.js').split('const engine=makeProver()')[0];
  const newEngine=()=>{
    const e=vm.runInNewContext(raw+'\nmakeProver()');
    e.rules[13]=null; // Mask by number. No stored content from that slot is used.
    return e;
  };
  const e=newEngine();
  const clean=get('Rules.lean').replace(/theorem r14 [\s\S]*?(?=theorem r15 )/,'');
  const before=e.solve('R','');
  if(e.rules[13] || /\br14\b/.test(clean)||before.status!=='unresolved')throw Error('rule not isolated');
  function needs(key){
    return e.rules.flatMap((rule,i)=>{
      if(!rule||rule[2]!==key[0])return [];
      const [op,pre]=rule, w=key.slice(1);
      if(op!=='='&&op!==(w.slice(-1)||'@'))return [];
      return [{id:i+1,req:[...pre].map(p=>p+(op==='='?w:w.slice(0,-1)))}];
    });
  }
  const known=new Set();
  for(const word of e.terms()){
    let changed=true;
    while(changed){
      changed=false;
      for(const p of 'GEHMROWCX'){
        const key=p+word;
        if(!known.has(key)&&needs(key).some(r=>r.req.every(x=>known.has(x)))){
          known.add(key);changed=true;
        }
      }
    }
  }
  // The teacher fixes the two target words, not the answer to the lemma search.
  const gaps=['FSP','LSP'].map(w=>{
    const paths=needs('H'+w);
    if(!known.has('R'+w)||paths.length!==1||paths[0].req.length!==1)throw Error('target');
    const k=paths[0].req[0];
    if(known.has(k)||needs(k).length)throw Error('expected missing input');
    return k;
  });
  if(gaps.join()!=='XFS,XLS')throw Error('other goal');
  const words=gaps.map(k=>k.slice(1,-1));
  const common=[...'GEHMROWCX'].filter(p=>words.every(w=>known.has(p+w)));
  const rows=[];
  const claims=[];
  for(let mask=0;mask<2**common.length;mask++){
    const pre=common.filter((_,i)=>mask>>i&1);
    const good=pre.join('');
    let witness=null,count=0;
    for(let n=2;n<=8;n++)for(let t=2;t<=8;t++){
      const ds=Array.from({length:n-1},(_,i)=>i+2);
      const P={G:n<=t,E:t%2===0,M:ds.every(d=>t%d===0)};
      const d=ds.find(d=>(t+1)%d===0);
      if(pre.every(p=>P[p])&&d){count++;witness??={n,t,d}}
    }
    const statement=['∀ n t : B,',...pre.map(p=>(p==='E'?'E t':p+' n t')+' →'),'X n (S t)'].join(' ');
    const name='candidate_'+(good||'empty');
    let body;
    if(witness){
      const {n,t,d}=witness;
      const inputs=pre.map(p=>'(by unfold '+p+'; decide)').join(' ');
      body=`theorem ${name} : ¬ (${statement}) := by
  intro h
  exact h ⟨${n}, by decide⟩ ⟨${t}, by decide⟩ ${inputs} ${d} (by decide) (by decide) (by decide)`;
    }else{
      body=`theorem ${name} : ${statement} := by
  intro n t ${pre.map(p=>'h'+p).join(' ')}
${pre.map(p=>'  unfold '+p+' at h'+p).join('\n')}
  intro d hd le divides
  change d ∣ t.val + 1 at divides
  grind [Nat.dvd_add_right, Nat.dvd_one]`;
    }
    claims.push(body+'\n#print axioms '+name);
    rows.push({pre:good,count,witness,name});
  }
  if(rows.length!==8)throw Error('candidate domain changed');
  save('Candidates.lean',file(clean,claims));
  checkLean('Candidates.lean',rows.map(r=>r.name));
  const minimal=rows.filter(r=>!r.witness&&!rows.some(s=>!s.witness&&s!==r&&[...s.pre].every(p=>r.pre.includes(p))));
  if(minimal.length!==1)throw Error('nonunique');
  const chosen=minimal[0],learned=[gaps[0].slice(-1),chosen.pre,gaps[0][0]];
  const bridge='theorem r14 {n t : B} (h : '+chosen.pre+' n t) : X n (S t) := '+chosen.name+' n t h';
  const added=file(clean,[...claims,bridge]);
  const restored=newEngine();
  restored.rules[13]=learned;
  const after=restored.solve('R','').proofs;
  if(after.map(r=>r.word).join()!=='FSP,LSP')throw Error('restore failed');
  save('Restored.lean',primeFile(added,after));
  checkLean('Restored.lean',[...rows.map(r=>r.name),'infinite_FSP','infinite_LSP']);
  const record={before:before.status,examined:before.examined,gaps,common,rows,learned,after:after.map(p=>p.word)};
  save('recovery.json',JSON.stringify(record,null,2)+'\n');
  return record;
}
