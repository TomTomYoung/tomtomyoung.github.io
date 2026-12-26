// No target word, prior proof, missing rule, or Lean tactic is an input to enumeration.
// Bit i is the i-th property in symbols. All arithmetic of terms uses BigInt.
export const symbols='GHMXREOWC', ops='=SDQFLP';
export const bit=c=>1<<symbols.indexOf(c);
export const mask=s=>[...s].reduce((m,c)=>m|bit(c),0);
export const sub=(a,b)=>(a&b)===a;
export const label=m=>[...symbols].filter(c=>m&bit(c)).join('');
export const sets=Array.from({length:512},(_,i)=>i);
export function sqrt(x){
  if(x<2n)return x;
  let a=x,b=(x+1n)/2n;
  while(b<a){a=b;b=(a+x/a)/2n}
  return a;
}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
export function least(x){for(let d=2n;d*d<=x;d++)if(x%d===0n)return d;return x}
export function terms(t){
  const x=BigInt(t);let fac=1n,lcm=1n;
  for(let d=2n;d<=x;d++){fac*=d;lcm=lcm/gcd(lcm,d)*d}
  return {'=':x,S:x+1n,D:2n*x,Q:x*x,F:fac,L:lcm,P:least(x)};
}
export function traits(x){
  const d=least(x),s=sqrt(x);
  let first=2n;while(x%first===0n)first++;
  const m=mask((x===d?'R':'C')+(x%2n===0n?'E':'O')+(s*s===x?'W':''));
  return n=>m|(x>=n?bit('G'):0)|(x>n?bit('H'):0)|(first>n?bit('M'):0)|(d>n?bit('X'):0);
}
export const columns=[...ops].flatMap(o=>[...symbols].map(p=>o+p));
export const minimal=a=>a.filter(x=>!a.some(y=>y!==x&&sub(y,x)));
export const maximal=a=>a.filter(x=>!a.some(y=>y!==x&&sub(x,y)));
export function collect(max=64,extra=[Number(terms(9).F+1n)]){
  const ns=[...new Set([...Array.from({length:max-1},(_,i)=>i+2),...extra])];
  const pool=[];
  for(let t=2;t<=max;t++){
    const v=terms(t),test=Object.fromEntries([...ops].map(op=>[op,traits(v[op])]));
    for(const n of ns){
      const row={n,t};
      for(const op of ops)row[op]=test[op](BigInt(n));
      pool.push(row);
    }
  }
  return pool;
}
// Finite testing proposes boundaries. A surviving candidate is not certified by this routine.
export function discover(pool=collect()){
  const groups=new Map();
  for(const r of pool){if(!groups.has(r['=']))groups.set(r['='],[]);groups.get(r['=']).push(r)}
  const seen=[...groups.keys()], possible=sets.filter(k=>seen.some(y=>sub(k,y)));
  const none=sets.filter(m=>!possible.includes(m));
  const vac=minimal(none);
  const supported=maximal(seen).map(m=>{const {n,t}=groups.get(m)[0];return {m,n,t}});
  const columnsData={};let yes=0,no=0,positive=0,negative=0;
  for(const c of columns){
    const [op,q]=c;
    const failures=new Map();
    for(const [m,rows] of groups){
      const bad=rows.find(r=>!(r[op]&bit(q)));
      if(bad)failures.set(m,bad);
    }
    const keys=[...failures.keys()];
    const left=possible.filter(m=>!keys.some(y=>sub(m,y)));
    const good=minimal(left);
    const bad=maximal(keys).map(m=>{const {n,t}=failures.get(m);return {m,n,t}});
    yes+=left.length;no+=possible.length-left.length;positive+=good.length;negative+=bad.length;
    columnsData[c]={good,bad};
  }
  const stats={samples:pool.length,profiles:seen.length,possible:possible.length,impossible:none.length,
    yes,no,vacuous:none.length*columns.length,positive,negative,conflicts:vac.length,support:supported.length};
  return {stats,vac,supported,columns:columnsData};
}
export const id=(c,m)=>'law_'+c.replace('=','I')+'_'+(label(m)||'nil');
export const refID=(c,m)=>id(c,m).replace('law_','bad_');
export function classify(a,c,m){
  const conflict=a.vac.find(k=>sub(k,m));
  if(conflict!==undefined)return {kind:'void',m:conflict,ref:'void_'+label(conflict)};
  const {good,bad}=a.columns[c];
  const ok=good.filter(k=>sub(k,m)),fail=bad.filter(x=>sub(m,x.m));
  if((ok.length>0)===(fail.length>0)||!a.supported.some(x=>sub(m,x.m)))throw Error('Uncertified boundary');
  if(ok.length)return {kind:'valid',m:ok[0],ref:id(c,ok[0])};
  return {kind:'false',...fail[0],ref:refID(c,fail[0].m)};
}
export function* cases(a){
  for(const c of columns)for(const m of sets)yield {c,m,result:classify(a,c,m)};
}
export function csv(a){
  const rows=['op,conclusion,premises,verdict,certificate,n,t'];
  for(const {c,m,result:r} of cases(a)) rows.push([c[0]==='='?'I':c[0],c[1],label(m),r.kind,r.ref,r.n??'',r.t??''].join(','));
  return rows.join('\n')+'\n';
}
