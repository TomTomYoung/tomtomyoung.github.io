(()=>{
// No proof text is supplied by the graph. Only validated node names and rule IDs
// become Lean identifiers. The premises are exactly the graph's "req" edges.
const op=/^[SDQFLP]{0,3}$/;
const key=/^[GHMXREOWC][SDQFLP]{0,3}$/;
const goal=/^H[RCW]?[EO]?$/;
function term(word) {
  if (typeof word!=='string'||!op.test(word)) throw Error("式の範囲外");
  return [...word].reduce((v,c)=>'('+c+' '+v+')','n');
}
function prop(k) {
  if(typeof k!=='string'||!key.test(k))throw Error("未定義の性質");
  return k[0]+('GHMX'.includes(k[0])?' n ':' ')+term(k.slice(1));
}
function line({key:k,id,req}) {
  if(!Number.isInteger(id)||id<1||id>28||!Array.isArray(req))throw Error('規則の形式エラー');
  const type=prop(k);
  const inputs=req.map(v=>{prop(v);return 'h'+v});
  if(id===1)inputs.push('n');
  if([16,17,25,28].includes(id))inputs.push(term(k.slice(1,-1)));
  return '  have h'+k+' : '+type+' := r'+String(id).padStart(2,'0')+' '+inputs.join(' ');
}
function certificate(record,target='HR'){
  const {word,steps}=record;term(word);
  if(!goal.test(target)||typeof target!=='string'||!Array.isArray(steps))throw Error("目標の形式エラー");
  const goals=[...target].map(c=>c+word);
  const conclusion=goals.map(prop).join(' ∧ ');
  const witnesses=goals.map(v=>'h'+v);
  return ['theorem cert_'+target+'_'+word+' (n : B) : '+conclusion+' := by',
          ...steps.map(line),'  exact '+(goals.length===1?witnesses[0]:'⟨'+witnesses.join(', ')+'⟩')].join('\n');
}
function finish(record) {
  const w=record.word;
  const expr=term(w);
  return `theorem above_${w} (a : Nat) : ∃ p : Nat, a < p ∧ Prime p := by
  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩
  obtain ⟨gt, prime⟩ := cert_HR_${w} n
  exact ⟨${expr}.val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, prime⟩

theorem infinite_${w} (xs : List Nat) : ∃ p : Nat, Prime p ∧ p ∉ xs := by
  obtain ⟨p, gt, prime⟩ := above_${w} (bound xs)
  exact ⟨p, prime, fun hp => Nat.not_le_of_lt gt (memBound hp)⟩

#check infinite_${w}
#print axioms infinite_${w}`;
}
function file(rules,code) {
  return rules.trimEnd()+'\n\nnamespace ProofNodes\n\n'+code.join('\n\n')+'\n\nend ProofNodes\n';
}
function primeFile(rules,records) {
  return file(rules,records.flatMap(r=>[certificate(r),finish(r)]));
}

const by=id=>document.getElementById(id)
const viewer=by('viewer'),choices=by('proofpick'),select=by('targetpick')
const titles={H:'整数',HE:'偶数',HO:'奇数',HR:'素数',HRO:'奇数の素数',HC:'合成数',HCE:'偶数の合成数',HCO:'奇数の合成数',HW:'平方数',HWE:'偶数の平方数',HWO:'奇数の平方数'}
const names={G:'n 以上',H:'n を超える',E:'偶数',O:'奇数',X:'2〜n に約数なし',M:'2〜n の公倍数',R:'素数',C:'合成数',W:'平方数'}
const engine2=makeProver(), item=(s,v)=>new Option(s,v)
const params=new URLSearchParams(location.search)
const input=params.get('proof')||'HR_FSP'
const [target,word]=input.split('_')
let pool=[],docs,go='HR',current,active
const expr=w=>[...w].reduce((x,c)=>{
 const b=x==='n'?'n':'('+x+')'
 return {D:'2'+b,S:x+'+1',Q:b+'²',F:b+'!',L:'L('+x+')',P:'P('+x+')'}[c]
},'n')
function graph(idx){
 const step=current.steps[idx], key=step.key
 active=key
 const parents=step.req
 const phrase=expr(key.slice(1))+' は '+names[key[0]]
 by('why').textContent=phrase+'。'+(parents.length?'参照する事実は '+parents.join(' と ')+'。':step.id===1?'n はそれ自身以上です。':'入力が 2 以上であることは型 B が保証します。')
 by('singleline').textContent=line(step).trim()
 for(const btn of by('facts').children){
  btn.setAttribute('aria-pressed',btn.dataset.key===key?'true':'false')
  btn.classList.toggle('input',parents.includes(btn.dataset.key))
 }
}
function draw(){
 current=pool[choices.selectedIndex]
 const w=current.word,id=go+'_'+w
 by('js').textContent=JSON.stringify(current,null,2)
 const proof=certificate(current,go)
 by('code').textContent=proof+(go==='HR'?'\n\n'+finish(current):'')
 by('genLink').href='../builder.html?k='+go.slice(1).replace(/[EO]/g,'')+'&s='+(go.match(/[EO]$/)?.[0]||'')+'&ops=SDQFLP&w='+w
 by('hist').hidden=go!=='HR'
 by('hist').textContent=w==='FSP'?'n = 5　　5! = 120　→　121 = 11²　→　11':'n = 5　　L(5) = 60　→　61　→　61'
 by('facts').replaceChildren()
 current.steps.forEach((step,i)=>{
  const b=document.createElement('button'); b.dataset.key=step.key
  const tag=document.createElement('b'),txt=document.createElement('span')
  tag.textContent=step.key
  txt.textContent=names[step.key[0]]
  const r=document.createElement('small')
  r.textContent='規則 '+String(step.id).padStart(2,'0')
  b.append(tag,txt,r); b.onclick=()=>graph(i);by('facts').append(b)
 })
 graph(Math.max(0,current.steps.findIndex(s=>s.id===14)))
 by('shortcuts').querySelectorAll('button').forEach(b=>b.setAttribute('aria-pressed',String(go==='HR'&&w===b.value)))
 by('status').textContent='検証記録を照合中'
 by('getlean').hidden=true
 if(docs){
  const [whole,report,source,prime]=docs
  const entry='cert_'+id
  const ok=Object.hasOwn(report['All.lean'],entry)&&whole.includes('\n'+proof+'\n#print axioms '+entry+'\n')&&(go!=='HR'||(prime.includes(proof+'\n\n'+finish(current))&&Object.hasOwn(report['Prime.lean'],'infinite_'+w)))
  by('status').textContent=ok?'Lean 4.24.0 検証済み　'+(go==='HR'?'infinite_'+w:entry):'検証記録との一致を確認できません'
  const ax=go==='HR'?report['Prime.lean']['infinite_'+w]:report['All.lean'][entry]
  by('deps').textContent=ok?'依存公理　'+(ax.join('、')||'なし'):''
  if(ok){
   by('getlean').hidden=false
   by('getlean').onclick=()=>{
    const t=go==='HR'?prime:file(source,[proof+'\n#print axioms '+entry])
    const a=document.createElement('a')
    a.href=URL.createObjectURL(new Blob([t],{type:'text/plain;charset=utf-8'}));a.download=go==='HR'?'Prime.lean':entry+'.lean'
    a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1500)
   }
  }
 }
 if(location.protocol!=='file:')history.replaceState(null,'','?proof='+id+location.hash)
}
function choose(k,w){
 go=k;select.value=k
 const s=k.match(/[EO]$/)?.[0]||'',a=k.slice(1).replace(/[EO]/g,'')
 pool=engine2.solve(a,s).proofs
 choices.replaceChildren(...pool.map(p=>item(p.word+'　'+expr(p.word),p.word)))
 if(pool.some(p=>p.word===w))choices.value=w
 draw()
}
for(const [k,v] of Object.entries(titles))select.add(item(v,k))
select.onchange=()=>choose(select.value);choices.onchange=draw
for(const b of by('shortcuts').querySelectorAll('button'))b.onclick=()=>choose('HR',b.value)
const reject=JSON.parse(by('bad').textContent)
function displayError(i){
 const r=reject[i];by('errorText').textContent=r.error+'\nexit: '+r.exit
 by('badFile').href=r.name;by('badFile').textContent=r.name
}
by('mistake').onchange=()=>displayError(by('mistake').selectedIndex)
displayError(0)
const valid=Object.hasOwn(titles,target)&&engine2.solve(target.slice(1).replace(/[EO]/g,''),target.match(/[EO]$/)?.[0]||'').proofs.some(r=>r.word===word)&&input===target+'_'+word
if(!valid)by('badLink').hidden=false
choose(valid?target:'HR',valid?word:'FSP')
Promise.all(['All.lean','results.json','Rules.lean','Prime.lean'].map(async f=>{
 const r=await fetch(f)
 if(!r.ok)throw Error(f)
 return f.endsWith('.json')?r.json():r.text()
})).then(d=>{docs=d;const old=active;draw();const i=current.steps.findIndex(s=>s.key===old);if(i>=0)graph(i)}).catch(()=>{by('status').textContent='記録を読み込めません。下の実行ログを確認してください。'})
})()
