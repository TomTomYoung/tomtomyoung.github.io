import {fileURLToPath} from 'node:url';
import fs from 'node:fs';
import {spawnSync} from 'node:child_process';
import {collect,discover,cases,label,csv,sub,bit,mask,id} from './search.mjs';
import {compile,join,prop} from './prove.mjs';
import {compare,delta,learned} from './graph.mjs';
process.chdir(fileURLToPath(new URL(".",import.meta.url)));
const get=f=>fs.readFileSync(f,'utf8');
const save=(f,s)=>fs.writeFileSync(f,s);
const assert=(b,s)=>{if(!b)throw Error(s)};
const log=[];
const note=x=>{log.push(x);console.log(x)};
function run(...args){
 const r=spawnSync('lean',args,{encoding:'utf8',maxBuffer:24*1024*1024});
 if(r.error||r.status!==0)throw r.error||Error((r.stdout+r.stderr).split('\n').filter(x=>!x.startsWith("'ProofNodes.")).join('\n').slice(0,3200));
 return (r.stdout+r.stderr).replaceAll('\r','').trim();
}
function check(name){
 const s=get(name);
 assert(!/\b(r14|r15|admit|sorry|axiom|native_decide|unsafe)\b/.test(s),'untrusted input '+name);
 const expected=[...s.matchAll(/^#print axioms (\w+)/gm)].map(m=>m[1]);
 const output=run('-DwarningAsError=true',name);
 const verified=new Set();
 for(const l of output.split('\n')){
   const r=/^'ProofNodes\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[(.+)\])$/.exec(l);
   assert(r&&(!r[2]||r[2].split(', ').every(a=>['propext','Quot.sound','Classical.choice'].includes(a))),'unrecognized output: '+l);
   verified.add(r[1]);
 }
 assert(verified.size===expected.length&&expected.every(s=>verified.has(s)),'missing result');
 log.push('$ lean -DwarningAsError=true '+name,output);
 note(name+' passed, #print axioms = '+verified.size+', exit = 0');
 return verified;
}
const version=run('--version');assert(version.includes('version 4.24.0,'),'select Lean 4.24.0');note(version);
save("run.txt","Verification in progress. A final PASS is required.\n");
const base=get('Base.lean')+'\n'+get('Tools.lean');
const samples=collect(),a=discover(samples);
const rules=compile(a);
save('Atlas.lean',join(base,rules));
const verified=check('Atlas.lean');
const counts={valid:0,false:0,void:0};
// Check every syntactic case by reusing a *proved* boundary in the sound direction.
const all=new Set();
for(const {c,m,result:r} of cases(a)){
  assert(verified.has(r.ref)&&!all.has(c+':'+m),'unverified or repeated case');
  all.add(c+':'+m); counts[r.kind]++;
  const live=a.supported.find(x=>sub(m,x.m));
  const sample=samples.find(s=>sub(m,s['=']));
  const refuted=samples.some(s=>sub(m,s['='])&&!(s[c[0]]&bit(c[1])));
  assert((!!sample)===(!!live)&&!!live===(r.kind!=='void')&&refuted===(r.kind==='false'),'sample discrepancy');
  if(live)assert(verified.has('live_'+label(live.m)),'unproved support');
  assert(r.kind==='false'?sub(m,r.m):sub(r.m,m),'direction of weakening');
}
assert(all.size===512*63,'coverage');
note('Coverage '+all.size+' '+JSON.stringify(counts));
save('cases.csv',csv(a));
const old=JSON.parse(get('compare.json'));
const {after,...stats}=compare(a,old);
const report=delta(a,old);
const table=learned(a);
assert(table.every(t=>verified.has(t.name)),'unproved rule');
note('Usable triples: '+stats.count+'; matched '+stats.matches+' of '+(old.length-1)+'; added '+stats.more);
const allNew=report.atoms.flatMap(row=>row.extra);
note('Atomic additions (depth 3): '+allNew.length);
note('Prime formulas (depth 4): '+report.long.old+' -> '+report.long.now+'; new '+report.long.extra.map(x=>x.word).join(', '));
const routes=[...report.longPaths,...after.HXCW,...allNew];
const expr=w=>[...w].reduce((t,o)=>'('+o+' '+t+')','n');
const type=k=>prop(k[0],expr(k.slice(1)));
const call=({key,name,arg,req})=>'  have h'+key+' : '+type(key)+' := '+name+' n'+(name==='r01'?'':' '+expr(arg))+req.map(p=>' h'+p).join('');
function cert({word:w,k,steps}){
 const goals=[...k].map(p=>p+w);
 const name='cert_'+k+'_'+w;
 const end=goals.length===1?'h'+goals[0]:'⟨'+goals.map(x=>'h'+x).join(', ')+'⟩';
 return ['theorem '+name+' (n : B) : '+goals.map(type).join(' ∧ ')+' := by',...steps.map(call),'  exact '+end,'#print axioms '+name].join('\n');
}
function finish({k,word:w}){
 const tag=k==='HR'?'prime':'square';
 const sig=k==='HR'?'Prime x':'(∀ d : Nat, 2 ≤ d → d ≤ a → ¬ d ∣ x) ∧ (∃ b : Nat, x = b*b) ∧ (∃ d : Nat, 2 ≤ d ∧ d < x ∧ d ∣ x)';
 const proof=k==='HR'?'result':'(fun d lo hi => result.1 d lo (Nat.le_trans hi (Nat.le_max_left a 2))), result.2.2, result.2.1';
 const name='unbounded_'+tag+'_'+w;
 return ['theorem '+name+' (a : Nat) : ∃ x : Nat, a < x ∧ '+sig+' := by',
 '  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩',
 '  obtain ⟨gt, result⟩ := cert_'+k+'_'+w+' n',
 '  exact ⟨'+expr(w)+'.val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, '+proof+'⟩',
 '#print axioms '+name].join('\n');
}
function eq({word:w}){
 const name='same_'+w;
 const proof=w.endsWith('QP')?'leastSquare':'leastAgain';
 return ['theorem '+name+' (n : B) : '+expr(w)+' = '+expr(w.slice(0,-2)+'P')+' := '+proof+' '+expr(w.slice(0,-2)),'#print axioms '+name].join('\n');
}
const used=new Set(routes.flatMap(r=>r.steps.map(s=>s.name)));
const small=rules.filter(x=>used.has(x.name));
const parts=[...routes.map(cert),...[...report.longPaths,...after.HXCW].map(finish),...report.long.extra.map(eq)];
save('Proofs.lean',join(base+'\n'+get('Consequences.lean'),[...small,...parts.map(text=>({text}))]));
check('Proofs.lean');
const pack={...a,stats:{...a.stats,...stats},old:old.slice(1).map(([op,p,q],i)=>[id(op+q,mask(p)),i+2]),atoms:report.atoms,long:report.long,primes:report.longPaths,squares:after.HXCW};
save('atlas.json',JSON.stringify(pack)+'\n');
note('PASS: '+all.size+' cases; '+routes.length+' proof graphs; '+report.long.extra.length+' route equalities.');
save('run.txt',log.join('\n')+'\n');
