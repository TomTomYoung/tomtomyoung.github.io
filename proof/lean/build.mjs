// Run from this directory with Node.js 20+.
import fs from 'node:fs';
import vm from 'node:vm';
import {certificate, primeFile, file} from './translate.mjs';
const src=fs.readFileSync('prover.js','utf8');
const engine=vm.runInNewContext(src+'\nmakeProver()', {console:{log(){}}});
const rules=fs.readFileSync('Rules.lean','utf8');
const emit=(name,s)=>fs.writeFileSync(name,s);
const records=engine.solve('R','').proofs;
if (records.map(r=>r.word).join()!=='FSP,LSP')throw Error('Unexpected routes');
emit('nodes.json',JSON.stringify(records,null,2)+'\n');
const input=JSON.parse(fs.readFileSync('nodes.json','utf8'));
emit('Prime.lean',primeFile(rules,input));
const all=new Map(),used=new Set();
let count=0,yes=0,no=0,open=0,tests=0;
for(let mask=0;mask<64;mask++){
 const allowed=[...engine.ops].filter((_,i)=>mask>>i&1).join('');
 for(const k of engine.kinds)for(const s of engine.parity){
   const {proofs,status}=engine.solve(k,s,allowed);
   ++tests;
   if(status==='proved')yes++;else if(status==='impossible')no++;else open++;
   for(const p of proofs){
     if(!engine.check(p,k,s,allowed))throw Error('Invalid source');
     ++count;
     p.steps.forEach(v=>used.add(v.id));
     const id='H'+k+s+'_'+p.word,lean=certificate(p,'H'+k+s);
     if(all.has(id)&&all.get(id)!==lean)throw Error('Conflicting proof '+id);
     all.set(id,lean);
   }
 }
}
if([count,all.size,tests,yes,no,open].join()!=='7200,550,768,350,64,354')throw Error('Unexpected totals');
const lines=[...all].sort(([a],[b])=>a<b?-1:a>b?1:0);
emit('All.lean',file(rules,lines.map(([id,code])=>code+'\n#print axioms cert_'+id)));
console.log('routes: '+records.map(r=>r.word+' ('+r.steps.length+' nodes)').join(', '));
console.log('settings: '+tests+' | proved: '+yes+' | unresolved: '+open+' | impossible: '+no);
console.log('occurrences: '+count+' | unique (goal, word): '+all.size+' | referenced rules: '+used.size);
console.log('rules outside generated records: '+engine.rules.map((_,i)=>i+1).filter(i=>!used.has(i)).join(','));
