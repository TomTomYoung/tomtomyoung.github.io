// No proof text is supplied by the graph. Only validated node names and rule IDs
// become Lean identifiers. The premises are exactly the graph's "req" edges.
const op=/^[SDQFLP]{0,3}$/;
const key=/^[GHMXREOWC][SDQFLP]{0,3}$/;
const goal=/^H[RCW]?[EO]?$/;
export function term(word) {
  if (typeof word!=='string'||!op.test(word)) throw Error("式の範囲外");
  return [...word].reduce((v,c)=>'('+c+' '+v+')','n');
}
export function prop(k) {
  if(typeof k!=='string'||!key.test(k))throw Error("未定義の性質");
  return k[0]+('GHMX'.includes(k[0])?' n ':' ')+term(k.slice(1));
}
export function line({key:k,id,req}) {
  if(!Number.isInteger(id)||id<1||id>28||!Array.isArray(req))throw Error('規則の形式エラー');
  const type=prop(k);
  const inputs=req.map(v=>{prop(v);return 'h'+v});
  if(id===1)inputs.push('n');
  if([16,17,25,28].includes(id))inputs.push(term(k.slice(1,-1)));
  return '  have h'+k+' : '+type+' := r'+String(id).padStart(2,'0')+' '+inputs.join(' ');
}
export function certificate(record,target='HR'){
  const {word,steps}=record;term(word);
  if(!goal.test(target)||typeof target!=='string'||!Array.isArray(steps))throw Error("目標の形式エラー");
  const goals=[...target].map(c=>c+word);
  const conclusion=goals.map(prop).join(' ∧ ');
  const witnesses=goals.map(v=>'h'+v);
  return ['theorem cert_'+target+'_'+word+' (n : B) : '+conclusion+' := by',
          ...steps.map(line),'  exact '+(goals.length===1?witnesses[0]:'⟨'+witnesses.join(', ')+'⟩')].join('\n');
}
export function finish(record) {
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
export function file(rules,code) {
  return rules.trimEnd()+'\n\nnamespace ProofNodes\n\n'+code.join('\n\n')+'\n\nend ProofNodes\n';
}
export function primeFile(rules,records) {
  return file(rules,records.flatMap(r=>[certificate(r),finish(r)]));
}
