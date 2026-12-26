import {fileURLToPath} from "node:url";
import fs from 'node:fs';
import vm from 'node:vm';
import {spawnSync} from 'node:child_process';
import {file,certificate} from './translate.mjs';
import {rediscover} from './recover.mjs';
process.chdir(fileURLToPath(new URL(".",import.meta.url)));
const get=p=>fs.readFileSync(p,'utf8');
const log=[];
function note(x){console.log(x);log.push(x)}
function lean(args){
 const run=spawnSync('lean',args,{encoding:'utf8',maxBuffer:8*1024*1024});
 if(run.error||run.status===null)throw run.error||Error('Lean interrupted');
 return {code:run.status,text:(run.stdout+run.stderr).replaceAll('\r','').trim()};
}
const version=lean(['--version']);
if(version.code!==0||!version.text.includes('version 4.24.0,'))throw Error('Select Lean 4.24.0 first.');
note(version.text);
await import('./build.mjs');
const results={};
function checkLean(name,expected){
 const src=get(name);
 if(/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(src))throw Error(name+' contains a disallowed shortcut');
 const r=lean(['-DwarningAsError=true',name]);
 if(r.code!==0)throw Error(r.text.slice(0,1600));
 const report={};
 for(const line of r.text.split('\n')){
   if(line.startsWith('ProofNodes.'))continue;
   const m=/^'ProofNodes\.([A-Za-z0-9_]+)' (?:does not depend on any axioms|depends on axioms: \[(.+)\])$/.exec(line);
   if(!m)throw Error('Unexpected diagnostic: '+line);
   const axs=m[2]?.split(', ')??[];
   if(axs.some(a=>!['propext','Quot.sound','Classical.choice'].includes(a)))throw Error('Unapproved axiom: '+line);
   report[m[1]]=axs;
 }
 if(Object.keys(report).length!==expected.length||expected.some(x=>!Object.hasOwn(report,x)))throw Error(name+' report incomplete');
 results[name]=report;
 note('$ lean -DwarningAsError=true '+name);
 note(r.text);note('exit: '+r.code);
}
const ruleNames=Array.from({length:28},(_,i)=>'r'+String(i+1).padStart(2,'0'));
const extras=[
  'theorem noEven (n p : B) (h : H n p) (r : R p) : ¬ E p := by\n  have ho := r24 r h\n  unfold O at ho\n  unfold E\n  omega',
  'theorem atFive : leastDiv (fact 5 + 1) = 11 ∧ leastDiv (common 5 + 1) = 61 := by decide',
  ...[...ruleNames,'noEven','atFive'].map(name=>'#print axioms '+name)
];
fs.writeFileSync('Audit.lean',file(get('Rules.lean'),extras));
checkLean('Audit.lean',[...ruleNames,'noEven','atFive']);
checkLean('Prime.lean',['infinite_FSP','infinite_LSP']);
const recovery=rediscover(checkLean);
note('gap: '+recovery.gaps.join(', ')+' | learned: '+recovery.learned.join(' ')+' | after: '+recovery.after.join(', '));
const rules=get('Rules.lean');
const nodes=JSON.parse(get('nodes.json'));
const engine=vm.runInNewContext(get('prover.js')+'\nmakeProver()',{console:{log(){}}});
const cases=[];
function reject(label,source,match){
 const name='Reject'+(cases.length+1)+'.lean';
 fs.writeFileSync(name,source);
 const r=lean(['-DwarningAsError=true',name]);
 if(r.code!==1||!r.text.includes(match)||!r.text.includes('error'))throw Error('Unexpected result: '+label+'\n'+r.text.slice(0,600));
 cases.push({name,label,exit:r.code,error:r.text});
 note('$ lean -DwarningAsError=true '+name+'  # expected rejection');
 note(r.text);note('exit: '+r.code);
}
const [first,other]=nodes;
const mixed=structuredClone(first);
mixed.steps.splice(2,0,other.steps[1]);
mixed.steps[3].req=['ML'];
reject('crossed input',file(rules,[certificate(mixed)]),'mismatch');
const missing=structuredClone(first);
missing.steps.pop();
reject('missing fact',file(rules,[certificate(missing)]),'hRFSP');
// Corrupt the JavaScript rule table alone. Lean's r16 stays unchanged.
engine.rules[15]=['Q','','R'];
const broken=engine.solve('R','').proofs.find(p=>p.word==='Q');
if(!broken||!engine.check(broken,'R',''))throw Error('control not accepted');
reject('false rule: Q implies R',file(rules,[certificate(broken)]),'mismatch');
fs.writeFileSync('rejections.json',JSON.stringify(cases,null,2)+'\n');
const names=[...get('All.lean').matchAll(/^theorem (cert_\w+)/gm)].map(m=>m[1]);
if(names.length!==550)throw Error('expected 550');
checkLean('All.lean',names);
note('PASS: two infinite-prime proofs, 550 goal/word pairs, 8 candidate decisions, 2 restored proofs, 3 expected rejections.');
fs.writeFileSync('verification.txt',log.join('\n')+'\n');
fs.writeFileSync('results.json',JSON.stringify(results,null,2)+'\n');
