function makeProver() {
  const ops = 'SDQFLP'
  const kinds = ['', 'R', 'C', 'W']
  const parity = ['', 'E', 'O']
  // 行は [末尾演算, 必要な性質, 出力する性質]。= は同じ式。@ は n。
  const rules = [
    ['@','','G'],
    ['S','G','H'], ['D','G','H'], ['Q','G','H'],
    ['F','G','G'], ['L','G','G'], ['F','H','H'], ['L','H','H'],
    ['=','H','G'],
    ['F','G','M'], ['L','G','M'], ['D','M','M'], ['Q','M','M'],
    ['S','M','X'], ['P','X','H'], ['P','','R'],
    ['D','','E'], ['=','M','E'], ['S','E','O'], ['S','O','E'],
    ['Q','E','E'], ['Q','O','O'], ['=','X','O'], ['=','RH','O'],
    ['Q','','W'], ['=','W','C'], ['=','EH','C'], ['D','','C']
  ]
  function inputs(word, id, out) {
    const rule = rules[id-1]
    if (!rule || rule[2] !== out) return null
    const [op, pre] = rule
    if (op !== '=' && op !== (word.slice(-1) || '@')) return null
    const arg = op === '=' ? word : word.slice(0,-1)
    return [...pre].map(p => p + arg)
  }
  const memo = new Map()
  function prove(key) {
    if (memo.has(key)) return memo.get(key)
    const word = key.slice(1)
    for (let id=1; id<=rules.length; id++) {
      const req = inputs(word, id, key[0])
      if (req && req.every(prove)) {
        const node = {key, id, req}
        memo.set(key, node)
        return node
      }
    }
    memo.set(key, null)
    return null
  }
  function terms(allowed=ops) {
    let row = [''], all = ['']
    const alphabet = [...ops].filter(ch => allowed.includes(ch))
    for (let i=1; i<=3; i++) {
      row = row.flatMap(w => alphabet.map(c => w+c))
      all.push(...row)
    }
    return all
  }
  function check(proof, kind, sign, allowed=ops) {
    if (!kinds.includes(kind) || !parity.includes(sign)) return false
    const legal = w => typeof w==='string' && w.length<=3 &&
      [...w].every(c=>ops.includes(c) && allowed.includes(c))
    if (!legal(proof.word)) return false
    const seen = new Set()
    for (const {key,id,req} of proof.steps) {
      if (!Number.isInteger(id) || seen.has(key) || !legal(key.slice(1))) return false
      const need = inputs(key.slice(1),id,key[0])
      if (!need || need.length!==req.length ||
          !need.every((v,i)=>v===req[i] && seen.has(v))) return false
      seen.add(key)
    }
    return [...('H'+kind+sign)].every(p=>seen.has(p+proof.word))
  }
  function solve(kind='R',sign='',allowed=ops) {
    if (!kinds.includes(kind) || !parity.includes(sign)) throw Error('目標が範囲外')
    const proofs = [], pool = terms(allowed)
    for (const word of pool) {
      const goals = [...('H'+kind+sign)].map(p=>p+word)
      if (!goals.every(prove)) continue
      const used = new Set(), steps = []
      function visit(key) {
        if (used.has(key)) return
        const node=prove(key)
        node.req.forEach(visit)
        steps.push({key:node.key,id:node.id,req:node.req.slice()})
        used.add(key)
      }
      goals.forEach(visit)
      const record={word,steps}
      if (!check(record,kind,sign,allowed)) throw Error('再検査に失敗')
      proofs.push(record)
    }
    const status = proofs.length ? 'proved' :
      kind==='R' && sign==='E' ? 'impossible' : 'unresolved'
    return {status,examined:pool.length,proofs}
  }
  return {solve, check, terms, rules, kinds, parity, ops}
}
function explain(engine, proof, kind, sign, allowed=engine.ops) {
  if (!engine.check(proof,kind,sign,allowed)) throw Error('根拠を再確認')
  function term(w) {
    let t='n'
    for (const op of w) {
      const b=t==='n'?t:'('+t+')'
      t={S:t+'+1', D:'2'+b, Q:b+'²',F:b+'!',L:'L('+t+')',P:'P('+t+')'}[op]
    }
    return t
  }
  const target={R:'素数',C:'合成数',W:'平方数','':'整数'}[kind]
  const qualifier={E:'偶数',O:'奇数','':''}[sign]
  const said=['n を 2 以上の任意の整数とする。']
  for(const {key,id} of proof.steps){
    const w=key.slice(1),v=term(w),t=term(w.slice(0,-1))
    const line={
      1:'', 2:t+' に 1 を足した '+v+' は n より大きい。',
      3:t+' は n 以上で正なので、2 倍した '+v+' は n を超える。',
      4:t+' は n 以上で 2 以上だから、'+v+' は n より大きい。',
      5:v+' は '+t+' の正の倍数だから n 以上である。',
      6:v+' は '+t+' の正の倍数だから n 以上である。',
      7:v+' は '+t+' 以上なので n を超える。',
      8:v+' は '+t+' 以上なので n を超える。',
      9:'',
      10:v+' の積には 2 から n までのすべての整数が含まれ、各整数で割り切れる。',
      11:v+' は最小公倍数の定義から 2 から n までの各整数で割り切れる。',
      12:'公倍数を 2 倍した '+v+' も同じ範囲の公倍数になる。',
      13:'公倍数を二乗した '+v+' も同じ範囲の公倍数になる。',
      14:v+' は 2 から n までのどの整数で割っても 1 余る。',
      15:'よって '+t+' の 2 以上の最小の約数 '+v+' は n より大きい。',
      16:v+' が合成数なら、さらに小さい 2 以上の約数があるので、最小性に反する。したがって素数である。',
      17:v+' は 2 の倍数である。',
      18:v+' は特に 2 で割り切れるので偶数である。',
      19:'偶数に 1 を足した '+v+' は奇数である。',
      20:'奇数に 1 を足した '+v+' は偶数である。',
      21:'偶数の平方 '+v+' は偶数である。',
      22:'奇数の平方 '+v+' は奇数である。',
      23:v+' は 2 で割り切れず奇数である。',
      24:v+' は 2 を超える素数なので奇数である。',
      25:v+' は '+t+' を二乗した平方数である。',
      26:v+' は 2 以上の整数の平方だから合成数である。',
      27:v+' は 2 より大きい偶数なので合成数である。',
      28:v+' は 2 と '+t+' の積で、両因子が 2 以上なので合成数である。'
    }[id]
    if(line)said.push(line)
  }
  const result=qualifier ? (kind ? qualifier+'であり、'+target+'でもある' : qualifier+'である') : target+'である'
  said.push('以上より、'+term(proof.word)+' は n を超え、'+result+'。')
  return said.join('')
}
const engine=makeProver()
const out=engine.solve('R','','SDQLP')
for (const proof of out.proofs) {
  console.log(proof.word,explain(engine,proof,'R','','SDQLP'))
}
