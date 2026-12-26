(()=>{
'use strict'
// No target word, prior proof, missing rule, or Lean tactic is an input to enumeration.
// Bit i is the i-th property in symbols. All arithmetic of terms uses BigInt.
const symbols='GHMXREOWC', ops='=SDQFLP';
const bit=c=>1<<symbols.indexOf(c);
const mask=s=>[...s].reduce((m,c)=>m|bit(c),0);
const sub=(a,b)=>(a&b)===a;
const label=m=>[...symbols].filter(c=>m&bit(c)).join('');
const sets=Array.from({length:512},(_,i)=>i);
function sqrt(x){
  if(x<2n)return x;
  let a=x,b=(x+1n)/2n;
  while(b<a){a=b;b=(a+x/a)/2n}
  return a;
}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function least(x){for(let d=2n;d*d<=x;d++)if(x%d===0n)return d;return x}
function terms(t){
  const x=BigInt(t);let fac=1n,lcm=1n;
  for(let d=2n;d<=x;d++){fac*=d;lcm=lcm/gcd(lcm,d)*d}
  return {'=':x,S:x+1n,D:2n*x,Q:x*x,F:fac,L:lcm,P:least(x)};
}
function traits(x){
  const d=least(x),s=sqrt(x);
  let first=2n;while(x%first===0n)first++;
  const m=mask((x===d?'R':'C')+(x%2n===0n?'E':'O')+(s*s===x?'W':''));
  return n=>m|(x>=n?bit('G'):0)|(x>n?bit('H'):0)|(first>n?bit('M'):0)|(d>n?bit('X'):0);
}
const columns=[...ops].flatMap(o=>[...symbols].map(p=>o+p));
const minimal=a=>a.filter(x=>!a.some(y=>y!==x&&sub(y,x)));
const maximal=a=>a.filter(x=>!a.some(y=>y!==x&&sub(x,y)));
function collect(max=64,extra=[Number(terms(9).F+1n)]){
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
function discover(pool=collect()){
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
const id=(c,m)=>'law_'+c.replace('=','I')+'_'+(label(m)||'nil');
const refID=(c,m)=>id(c,m).replace('law_','bad_');
function classify(a,c,m){
  const conflict=a.vac.find(k=>sub(k,m));
  if(conflict!==undefined)return {kind:'void',m:conflict,ref:'void_'+label(conflict)};
  const {good,bad}=a.columns[c];
  const ok=good.filter(k=>sub(k,m)),fail=bad.filter(x=>sub(m,x.m));
  if((ok.length>0)===(fail.length>0)||!a.supported.some(x=>sub(m,x.m)))throw Error('Uncertified boundary');
  if(ok.length)return {kind:'valid',m:ok[0],ref:id(c,ok[0])};
  return {kind:'false',...fail[0],ref:refID(c,fail[0].m)};
}
function* cases(a){
  for(const c of columns)for(const m of sets)yield {c,m,result:classify(a,c,m)};
}
function csv(a){
  const rows=['op,conclusion,premises,verdict,certificate,n,t'];
  for(const {c,m,result:r} of cases(a)) rows.push([c[0]==='='?'I':c[0],c[1],label(m),r.kind,r.ref,r.n??'',r.t??''].join(','));
  return rows.join('\n')+'\n';
}

const atlas={"stats":{"samples":4032,"profiles":21,"possible":134,"impossible":378,"yes":3891,"no":4551,"vacuous":23814,"positive":138,"negative":192,"conflicts":8,"support":4,"matches":27,"more":102,"count":129,"diff":{"H":{"before":143,"cut":141,"after":143,"added":[]},"HE":{"before":103,"cut":103,"after":103,"added":[]},"HO":{"before":26,"cut":24,"after":26,"added":[]},"HR":{"before":2,"cut":0,"after":2,"added":[]},"HRE":{"before":0,"cut":0,"after":0,"added":[]},"HRO":{"before":2,"cut":0,"after":2,"added":[]},"HC":{"before":113,"cut":113,"after":113,"added":[]},"HCE":{"before":103,"cut":103,"after":103,"added":[]},"HCO":{"before":3,"cut":3,"after":3,"added":[]},"HW":{"before":31,"cut":31,"after":31,"added":[]},"HWE":{"before":21,"cut":21,"after":21,"added":[]},"HWO":{"before":3,"cut":3,"after":3,"added":[]},"HXCW":{"before":0,"cut":0,"after":2,"added":["FSQ","LSQ"]}}},"vac":[12,22,40,50,68,96,144,272],"supported":[{"m":53,"n":2,"t":2},{"m":91,"n":2,"t":3},{"m":423,"n":2,"t":4},{"m":459,"n":2,"t":9}],"columns":{"=G":{"good":[1,2,4,8],"bad":[{"m":48,"n":3,"t":2},{"m":80,"n":4,"t":3},{"m":416,"n":5,"t":4},{"m":448,"n":10,"t":9}]},"=H":{"good":[2,8,132,260],"bad":[{"m":53,"n":2,"t":2},{"m":81,"n":3,"t":3},{"m":417,"n":4,"t":4},{"m":449,"n":9,"t":9}]},"=M":{"good":[4,49],"bad":[{"m":48,"n":3,"t":2},{"m":91,"n":2,"t":3},{"m":419,"n":3,"t":4},{"m":459,"n":2,"t":9}]},"=X":{"good":[8,18],"bad":[{"m":53,"n":2,"t":2},{"m":81,"n":3,"t":3},{"m":423,"n":2,"t":4},{"m":451,"n":3,"t":9}]},"=R":{"good":[16],"bad":[{"m":423,"n":2,"t":4},{"m":459,"n":2,"t":9}]},"=E":{"good":[4,32],"bad":[{"m":91,"n":2,"t":3},{"m":459,"n":2,"t":9}]},"=O":{"good":[8,18,64],"bad":[{"m":53,"n":2,"t":2},{"m":423,"n":2,"t":4}]},"=W":{"good":[128],"bad":[{"m":53,"n":2,"t":2},{"m":91,"n":2,"t":3},{"m":295,"n":2,"t":6},{"m":331,"n":2,"t":15}]},"=C":{"good":[6,34,128,256],"bad":[{"m":53,"n":2,"t":2},{"m":91,"n":2,"t":3}]},"SG":{"good":[1,2,4,8],"bad":[{"m":48,"n":4,"t":2},{"m":80,"n":5,"t":3},{"m":416,"n":6,"t":4},{"m":448,"n":11,"t":9}]},"SH":{"good":[1,2,4,8],"bad":[{"m":48,"n":3,"t":2},{"m":80,"n":4,"t":3},{"m":416,"n":5,"t":4},{"m":448,"n":10,"t":9}]},"SM":{"good":[],"bad":[{"m":53,"n":2,"t":2},{"m":91,"n":4,"t":5},{"m":423,"n":2,"t":4},{"m":459,"n":3,"t":25}]},"SX":{"good":[4,49],"bad":[{"m":48,"n":3,"t":2},{"m":91,"n":2,"t":3},{"m":419,"n":5,"t":64},{"m":459,"n":2,"t":9}]},"SR":{"good":[20,48],"bad":[{"m":91,"n":2,"t":3},{"m":423,"n":2,"t":64},{"m":459,"n":2,"t":9}]},"SE":{"good":[8,18,64],"bad":[{"m":53,"n":2,"t":2},{"m":423,"n":2,"t":4}]},"SO":{"good":[4,32],"bad":[{"m":91,"n":2,"t":3},{"m":459,"n":2,"t":9}]},"SW":{"good":[],"bad":[{"m":53,"n":2,"t":2},{"m":91,"n":2,"t":5},{"m":423,"n":2,"t":4},{"m":459,"n":2,"t":9}]},"SC":{"good":[8,18,64],"bad":[{"m":53,"n":2,"t":2},{"m":423,"n":2,"t":4}]},"DG":{"good":[1,2,4,8],"bad":[{"m":48,"n":5,"t":2},{"m":80,"n":7,"t":3},{"m":416,"n":9,"t":4},{"m":448,"n":19,"t":9}]},"DH":{"good":[1,2,4,8],"bad":[{"m":48,"n":4,"t":2},{"m":80,"n":6,"t":3},{"m":416,"n":8,"t":4},{"m":448,"n":18,"t":9}]},"DM":{"good":[4,49],"bad":[{"m":48,"n":3,"t":2},{"m":91,"n":3,"t":5},{"m":419,"n":3,"t":4},{"m":459,"n":3,"t":25}]},"DX":{"good":[],"bad":[{"m":53,"n":2,"t":2},{"m":91,"n":2,"t":3},{"m":423,"n":2,"t":4},{"m":459,"n":2,"t":9}]},"DR":{"good":[],"bad":[{"m":53,"n":2,"t":2},{"m":91,"n":2,"t":3},{"m":423,"n":2,"t":4},{"m":459,"n":2,"t":9}]},"DE":{"good":[0],"bad":[]},"DO":{"good":[],"bad":[{"m":53,"n":2,"t":2},{"m":91,"n":2,"t":3},{"m":423,"n":2,"t":4},{"m":459,"n":2,"t":9}]},"DW":{"good":[20,48],"bad":[{"m":91,"n":2,"t":3},{"m":423,"n":2,"t":4},{"m":459,"n":2,"t":9}]},"DC":{"good":[0],"bad":[]},"QG":{"good":[1,2,4,8],"bad":[{"m":48,"n":5,"t":2},{"m":80,"n":10,"t":3},{"m":416,"n":17,"t":4},{"m":448,"n":362881,"t":9}]},"QH":{"good":[1,2,4,8],"bad":[{"m":48,"n":4,"t":2},{"m":80,"n":9,"t":3},{"m":416,"n":16,"t":4},{"m":448,"n":362881,"t":9}]},"QM":{"good":[4,49],"bad":[{"m":48,"n":3,"t":2},{"m":91,"n":2,"t":3},{"m":419,"n":3,"t":4},{"m":459,"n":2,"t":9}]},"QX":{"good":[8,18],"bad":[{"m":53,"n":2,"t":2},{"m":81,"n":3,"t":3},{"m":423,"n":2,"t":4},{"m":451,"n":3,"t":9}]},"QR":{"good":[],"bad":[{"m":53,"n":2,"t":2},{"m":91,"n":2,"t":3},{"m":423,"n":2,"t":4},{"m":459,"n":2,"t":9}]},"QE":{"good":[4,32],"bad":[{"m":91,"n":2,"t":3},{"m":459,"n":2,"t":9}]},"QO":{"good":[8,18,64],"bad":[{"m":53,"n":2,"t":2},{"m":423,"n":2,"t":4}]},"QW":{"good":[0],"bad":[]},"QC":{"good":[0],"bad":[]},"FG":{"good":[1,2,4,8],"bad":[{"m":48,"n":3,"t":2},{"m":80,"n":7,"t":3},{"m":416,"n":25,"t":4},{"m":448,"n":362881,"t":9}]},"FH":{"good":[2,8,65,129,132,257,260],"bad":[{"m":53,"n":2,"t":2},{"m":80,"n":6,"t":3},{"m":416,"n":24,"t":4},{"m":448,"n":362881,"t":9}]},"FM":{"good":[1,2,4,8],"bad":[{"m":48,"n":3,"t":2},{"m":80,"n":4,"t":3},{"m":416,"n":5,"t":4},{"m":448,"n":11,"t":9}]},"FX":{"good":[],"bad":[{"m":53,"n":2,"t":2},{"m":91,"n":2,"t":3},{"m":423,"n":2,"t":4},{"m":459,"n":2,"t":9}]},"FR":{"good":[20,48],"bad":[{"m":91,"n":2,"t":3},{"m":423,"n":2,"t":4},{"m":459,"n":2,"t":9}]},"FE":{"good":[0],"bad":[]},"FO":{"good":[],"bad":[{"m":53,"n":2,"t":2},{"m":91,"n":2,"t":3},{"m":423,"n":2,"t":4},{"m":459,"n":2,"t":9}]},"FW":{"good":[],"bad":[{"m":53,"n":2,"t":2},{"m":91,"n":2,"t":3},{"m":423,"n":2,"t":4},{"m":459,"n":2,"t":9}]},"FC":{"good":[2,8,64,128,256],"bad":[{"m":53,"n":2,"t":2}]},"LG":{"good":[1,2,4,8],"bad":[{"m":48,"n":3,"t":2},{"m":80,"n":7,"t":3},{"m":416,"n":13,"t":4},{"m":448,"n":362881,"t":9}]},"LH":{"good":[2,8,65,129,132,257,260],"bad":[{"m":53,"n":2,"t":2},{"m":80,"n":6,"t":3},{"m":416,"n":12,"t":4},{"m":448,"n":362881,"t":9}]},"LM":{"good":[1,2,4,8],"bad":[{"m":48,"n":3,"t":2},{"m":80,"n":4,"t":3},{"m":416,"n":5,"t":4},{"m":448,"n":11,"t":9}]},"LX":{"good":[],"bad":[{"m":53,"n":2,"t":2},{"m":91,"n":2,"t":3},{"m":423,"n":2,"t":4},{"m":459,"n":2,"t":9}]},"LR":{"good":[20,48],"bad":[{"m":91,"n":2,"t":3},{"m":423,"n":2,"t":4},{"m":459,"n":2,"t":9}]},"LE":{"good":[0],"bad":[]},"LO":{"good":[],"bad":[{"m":53,"n":2,"t":2},{"m":91,"n":2,"t":3},{"m":423,"n":2,"t":4},{"m":459,"n":2,"t":9}]},"LW":{"good":[],"bad":[{"m":53,"n":2,"t":2},{"m":91,"n":2,"t":3},{"m":423,"n":2,"t":4},{"m":459,"n":2,"t":9}]},"LC":{"good":[2,8,64,128,256],"bad":[{"m":53,"n":2,"t":2}]},"PG":{"good":[8,17,18,20],"bad":[{"m":48,"n":3,"t":2},{"m":80,"n":4,"t":3},{"m":423,"n":3,"t":36},{"m":451,"n":4,"t":9}]},"PH":{"good":[8,18],"bad":[{"m":53,"n":2,"t":2},{"m":81,"n":3,"t":3},{"m":423,"n":2,"t":4},{"m":451,"n":3,"t":9}]},"PM":{"good":[20,49],"bad":[{"m":48,"n":3,"t":2},{"m":91,"n":2,"t":3},{"m":423,"n":3,"t":36},{"m":459,"n":2,"t":9}]},"PX":{"good":[8,18],"bad":[{"m":53,"n":2,"t":2},{"m":81,"n":3,"t":3},{"m":423,"n":2,"t":4},{"m":451,"n":3,"t":9}]},"PR":{"good":[0],"bad":[]},"PE":{"good":[4,32],"bad":[{"m":91,"n":2,"t":3},{"m":459,"n":2,"t":9}]},"PO":{"good":[8,18,64],"bad":[{"m":53,"n":2,"t":2},{"m":423,"n":2,"t":4}]},"PW":{"good":[],"bad":[{"m":53,"n":2,"t":2},{"m":91,"n":2,"t":3},{"m":423,"n":2,"t":4},{"m":459,"n":2,"t":9}]},"PC":{"good":[],"bad":[{"m":53,"n":2,"t":2},{"m":91,"n":2,"t":3},{"m":423,"n":2,"t":4},{"m":459,"n":2,"t":9}]}},"old":[["law_SH_G",2],["law_DH_G",3],["law_QH_G",4],["law_FG_G",5],["law_LG_G",6],["law_FH_H",7],["law_LH_H",8],["law_IG_H",9],["law_FM_G",10],["law_LM_G",11],["law_DM_M",12],["law_QM_M",13],["law_SX_M",14],["law_PH_X",15],["law_PR_nil",16],["law_DE_nil",17],["law_IE_M",18],["law_SO_E",19],["law_SE_O",20],["law_QE_E",21],["law_QO_O",22],["law_IO_X",23],["law_IO_HR",24],["law_QW_nil",25],["law_IC_W",26],["law_IC_HE",27],["law_DC_nil",28]],"atoms":[{"k":"G","old":158,"now":158,"extra":[]},{"k":"H","old":143,"now":143,"extra":[]},{"k":"M","old":94,"now":94,"extra":[]},{"k":"X","old":16,"now":20,"extra":[{"k":"X","word":"FSQ","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"MF","name":"law_FM_G","arg":"","req":["G"]},{"key":"XFS","name":"law_SX_M","arg":"F","req":["MF"]},{"key":"XFSQ","name":"law_QX_X","arg":"FS","req":["XFS"]}]},{"k":"X","word":"FSP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"MF","name":"law_FM_G","arg":"","req":["G"]},{"key":"XFS","name":"law_SX_M","arg":"F","req":["MF"]},{"key":"XFSP","name":"law_PX_X","arg":"FS","req":["XFS"]}]},{"k":"X","word":"LSQ","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"ML","name":"law_LM_G","arg":"","req":["G"]},{"key":"XLS","name":"law_SX_M","arg":"L","req":["ML"]},{"key":"XLSQ","name":"law_QX_X","arg":"LS","req":["XLS"]}]},{"k":"X","word":"LSP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"ML","name":"law_LM_G","arg":"","req":["G"]},{"key":"XLS","name":"law_SX_M","arg":"L","req":["ML"]},{"key":"XLSP","name":"law_PX_X","arg":"LS","req":["XLS"]}]}]},{"k":"R","old":43,"now":52,"extra":[{"k":"R","word":"DPS","steps":[{"key":"RDP","name":"law_PR_nil","arg":"D","req":[]},{"key":"ED","name":"law_DE_nil","arg":"","req":[]},{"key":"EDP","name":"law_PE_E","arg":"D","req":["ED"]},{"key":"RDPS","name":"law_SR_RE","arg":"DP","req":["RDP","EDP"]}]},{"k":"R","word":"DPF","steps":[{"key":"RDP","name":"law_PR_nil","arg":"D","req":[]},{"key":"ED","name":"law_DE_nil","arg":"","req":[]},{"key":"EDP","name":"law_PE_E","arg":"D","req":["ED"]},{"key":"RDPF","name":"law_FR_RE","arg":"DP","req":["RDP","EDP"]}]},{"k":"R","word":"DPL","steps":[{"key":"RDP","name":"law_PR_nil","arg":"D","req":[]},{"key":"ED","name":"law_DE_nil","arg":"","req":[]},{"key":"EDP","name":"law_PE_E","arg":"D","req":["ED"]},{"key":"RDPL","name":"law_LR_RE","arg":"DP","req":["RDP","EDP"]}]},{"k":"R","word":"FPS","steps":[{"key":"RFP","name":"law_PR_nil","arg":"F","req":[]},{"key":"G","name":"r01","arg":"","req":[]},{"key":"MF","name":"law_FM_G","arg":"","req":["G"]},{"key":"EFP","name":"law_PE_M","arg":"F","req":["MF"]},{"key":"RFPS","name":"law_SR_RE","arg":"FP","req":["RFP","EFP"]}]},{"k":"R","word":"FPF","steps":[{"key":"RFP","name":"law_PR_nil","arg":"F","req":[]},{"key":"G","name":"r01","arg":"","req":[]},{"key":"MF","name":"law_FM_G","arg":"","req":["G"]},{"key":"EFP","name":"law_PE_M","arg":"F","req":["MF"]},{"key":"RFPF","name":"law_FR_RE","arg":"FP","req":["RFP","EFP"]}]},{"k":"R","word":"FPL","steps":[{"key":"RFP","name":"law_PR_nil","arg":"F","req":[]},{"key":"G","name":"r01","arg":"","req":[]},{"key":"MF","name":"law_FM_G","arg":"","req":["G"]},{"key":"EFP","name":"law_PE_M","arg":"F","req":["MF"]},{"key":"RFPL","name":"law_LR_RE","arg":"FP","req":["RFP","EFP"]}]},{"k":"R","word":"LPS","steps":[{"key":"RLP","name":"law_PR_nil","arg":"L","req":[]},{"key":"G","name":"r01","arg":"","req":[]},{"key":"ML","name":"law_LM_G","arg":"","req":["G"]},{"key":"ELP","name":"law_PE_M","arg":"L","req":["ML"]},{"key":"RLPS","name":"law_SR_RE","arg":"LP","req":["RLP","ELP"]}]},{"k":"R","word":"LPF","steps":[{"key":"RLP","name":"law_PR_nil","arg":"L","req":[]},{"key":"G","name":"r01","arg":"","req":[]},{"key":"ML","name":"law_LM_G","arg":"","req":["G"]},{"key":"ELP","name":"law_PE_M","arg":"L","req":["ML"]},{"key":"RLPF","name":"law_FR_RE","arg":"LP","req":["RLP","ELP"]}]},{"k":"R","word":"LPL","steps":[{"key":"RLP","name":"law_PR_nil","arg":"L","req":[]},{"key":"G","name":"r01","arg":"","req":[]},{"key":"ML","name":"law_LM_G","arg":"","req":["G"]},{"key":"ELP","name":"law_PE_M","arg":"L","req":["ML"]},{"key":"RLPL","name":"law_LR_RE","arg":"LP","req":["RLP","ELP"]}]}]},{"k":"E","old":130,"now":186,"extra":[{"k":"E","word":"DP","steps":[{"key":"ED","name":"law_DE_nil","arg":"","req":[]},{"key":"EDP","name":"law_PE_E","arg":"D","req":["ED"]}]},{"k":"E","word":"FP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"MF","name":"law_FM_G","arg":"","req":["G"]},{"key":"EFP","name":"law_PE_M","arg":"F","req":["MF"]}]},{"k":"E","word":"LP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"ML","name":"law_LM_G","arg":"","req":["G"]},{"key":"ELP","name":"law_PE_M","arg":"L","req":["ML"]}]},{"k":"E","word":"PF","steps":[{"key":"EPF","name":"law_FE_nil","arg":"P","req":[]}]},{"k":"E","word":"PL","steps":[{"key":"EPL","name":"law_LE_nil","arg":"P","req":[]}]},{"k":"E","word":"SDP","steps":[{"key":"ESD","name":"law_DE_nil","arg":"S","req":[]},{"key":"ESDP","name":"law_PE_E","arg":"SD","req":["ESD"]}]},{"k":"E","word":"SFP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"GS","name":"law_SG_G","arg":"","req":["G"]},{"key":"MSF","name":"law_FM_G","arg":"S","req":["GS"]},{"key":"ESFP","name":"law_PE_M","arg":"SF","req":["MSF"]}]},{"k":"E","word":"SLP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"GS","name":"law_SG_G","arg":"","req":["G"]},{"key":"MSL","name":"law_LM_G","arg":"S","req":["GS"]},{"key":"ESLP","name":"law_PE_M","arg":"SL","req":["MSL"]}]},{"k":"E","word":"SPF","steps":[{"key":"ESPF","name":"law_FE_nil","arg":"SP","req":[]}]},{"k":"E","word":"SPL","steps":[{"key":"ESPL","name":"law_LE_nil","arg":"SP","req":[]}]},{"k":"E","word":"DDP","steps":[{"key":"EDD","name":"law_DE_nil","arg":"D","req":[]},{"key":"EDDP","name":"law_PE_E","arg":"DD","req":["EDD"]}]},{"k":"E","word":"DQP","steps":[{"key":"ED","name":"law_DE_nil","arg":"","req":[]},{"key":"EDQ","name":"law_QE_E","arg":"D","req":["ED"]},{"key":"EDQP","name":"law_PE_E","arg":"DQ","req":["EDQ"]}]},{"k":"E","word":"DFP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"GD","name":"law_DG_G","arg":"","req":["G"]},{"key":"MDF","name":"law_FM_G","arg":"D","req":["GD"]},{"key":"EDFP","name":"law_PE_M","arg":"DF","req":["MDF"]}]},{"k":"E","word":"DLP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"GD","name":"law_DG_G","arg":"","req":["G"]},{"key":"MDL","name":"law_LM_G","arg":"D","req":["GD"]},{"key":"EDLP","name":"law_PE_M","arg":"DL","req":["MDL"]}]},{"k":"E","word":"DPQ","steps":[{"key":"ED","name":"law_DE_nil","arg":"","req":[]},{"key":"EDP","name":"law_PE_E","arg":"D","req":["ED"]},{"key":"EDPQ","name":"law_QE_E","arg":"DP","req":["EDP"]}]},{"k":"E","word":"DPF","steps":[{"key":"EDPF","name":"law_FE_nil","arg":"DP","req":[]}]},{"k":"E","word":"DPL","steps":[{"key":"EDPL","name":"law_LE_nil","arg":"DP","req":[]}]},{"k":"E","word":"DPP","steps":[{"key":"ED","name":"law_DE_nil","arg":"","req":[]},{"key":"EDP","name":"law_PE_E","arg":"D","req":["ED"]},{"key":"EDPP","name":"law_PE_E","arg":"DP","req":["EDP"]}]},{"k":"E","word":"QDP","steps":[{"key":"EQD","name":"law_DE_nil","arg":"Q","req":[]},{"key":"EQDP","name":"law_PE_E","arg":"QD","req":["EQD"]}]},{"k":"E","word":"QFP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"GQ","name":"law_QG_G","arg":"","req":["G"]},{"key":"MQF","name":"law_FM_G","arg":"Q","req":["GQ"]},{"key":"EQFP","name":"law_PE_M","arg":"QF","req":["MQF"]}]},{"k":"E","word":"QLP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"GQ","name":"law_QG_G","arg":"","req":["G"]},{"key":"MQL","name":"law_LM_G","arg":"Q","req":["GQ"]},{"key":"EQLP","name":"law_PE_M","arg":"QL","req":["MQL"]}]},{"k":"E","word":"QPF","steps":[{"key":"EQPF","name":"law_FE_nil","arg":"QP","req":[]}]},{"k":"E","word":"QPL","steps":[{"key":"EQPL","name":"law_LE_nil","arg":"QP","req":[]}]},{"k":"E","word":"FDP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"MF","name":"law_FM_G","arg":"","req":["G"]},{"key":"MFD","name":"law_DM_M","arg":"F","req":["MF"]},{"key":"EFDP","name":"law_PE_M","arg":"FD","req":["MFD"]}]},{"k":"E","word":"FQP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"MF","name":"law_FM_G","arg":"","req":["G"]},{"key":"MFQ","name":"law_QM_M","arg":"F","req":["MF"]},{"key":"EFQP","name":"law_PE_M","arg":"FQ","req":["MFQ"]}]},{"k":"E","word":"FFP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"GF","name":"law_FG_G","arg":"","req":["G"]},{"key":"MFF","name":"law_FM_G","arg":"F","req":["GF"]},{"key":"EFFP","name":"law_PE_M","arg":"FF","req":["MFF"]}]},{"k":"E","word":"FLP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"GF","name":"law_FG_G","arg":"","req":["G"]},{"key":"MFL","name":"law_LM_G","arg":"F","req":["GF"]},{"key":"EFLP","name":"law_PE_M","arg":"FL","req":["MFL"]}]},{"k":"E","word":"FPQ","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"MF","name":"law_FM_G","arg":"","req":["G"]},{"key":"EFP","name":"law_PE_M","arg":"F","req":["MF"]},{"key":"EFPQ","name":"law_QE_E","arg":"FP","req":["EFP"]}]},{"k":"E","word":"FPF","steps":[{"key":"EFPF","name":"law_FE_nil","arg":"FP","req":[]}]},{"k":"E","word":"FPL","steps":[{"key":"EFPL","name":"law_LE_nil","arg":"FP","req":[]}]},{"k":"E","word":"FPP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"MF","name":"law_FM_G","arg":"","req":["G"]},{"key":"EFP","name":"law_PE_M","arg":"F","req":["MF"]},{"key":"EFPP","name":"law_PE_E","arg":"FP","req":["EFP"]}]},{"k":"E","word":"LDP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"ML","name":"law_LM_G","arg":"","req":["G"]},{"key":"MLD","name":"law_DM_M","arg":"L","req":["ML"]},{"key":"ELDP","name":"law_PE_M","arg":"LD","req":["MLD"]}]},{"k":"E","word":"LQP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"ML","name":"law_LM_G","arg":"","req":["G"]},{"key":"MLQ","name":"law_QM_M","arg":"L","req":["ML"]},{"key":"ELQP","name":"law_PE_M","arg":"LQ","req":["MLQ"]}]},{"k":"E","word":"LFP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"GL","name":"law_LG_G","arg":"","req":["G"]},{"key":"MLF","name":"law_FM_G","arg":"L","req":["GL"]},{"key":"ELFP","name":"law_PE_M","arg":"LF","req":["MLF"]}]},{"k":"E","word":"LLP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"GL","name":"law_LG_G","arg":"","req":["G"]},{"key":"MLL","name":"law_LM_G","arg":"L","req":["GL"]},{"key":"ELLP","name":"law_PE_M","arg":"LL","req":["MLL"]}]},{"k":"E","word":"LPQ","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"ML","name":"law_LM_G","arg":"","req":["G"]},{"key":"ELP","name":"law_PE_M","arg":"L","req":["ML"]},{"key":"ELPQ","name":"law_QE_E","arg":"LP","req":["ELP"]}]},{"k":"E","word":"LPF","steps":[{"key":"ELPF","name":"law_FE_nil","arg":"LP","req":[]}]},{"k":"E","word":"LPL","steps":[{"key":"ELPL","name":"law_LE_nil","arg":"LP","req":[]}]},{"k":"E","word":"LPP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"ML","name":"law_LM_G","arg":"","req":["G"]},{"key":"ELP","name":"law_PE_M","arg":"L","req":["ML"]},{"key":"ELPP","name":"law_PE_E","arg":"LP","req":["ELP"]}]},{"k":"E","word":"PSF","steps":[{"key":"EPSF","name":"law_FE_nil","arg":"PS","req":[]}]},{"k":"E","word":"PSL","steps":[{"key":"EPSL","name":"law_LE_nil","arg":"PS","req":[]}]},{"k":"E","word":"PDF","steps":[{"key":"EPDF","name":"law_FE_nil","arg":"PD","req":[]}]},{"k":"E","word":"PDL","steps":[{"key":"EPDL","name":"law_LE_nil","arg":"PD","req":[]}]},{"k":"E","word":"PDP","steps":[{"key":"EPD","name":"law_DE_nil","arg":"P","req":[]},{"key":"EPDP","name":"law_PE_E","arg":"PD","req":["EPD"]}]},{"k":"E","word":"PQF","steps":[{"key":"EPQF","name":"law_FE_nil","arg":"PQ","req":[]}]},{"k":"E","word":"PQL","steps":[{"key":"EPQL","name":"law_LE_nil","arg":"PQ","req":[]}]},{"k":"E","word":"PFQ","steps":[{"key":"EPF","name":"law_FE_nil","arg":"P","req":[]},{"key":"EPFQ","name":"law_QE_E","arg":"PF","req":["EPF"]}]},{"k":"E","word":"PFF","steps":[{"key":"EPFF","name":"law_FE_nil","arg":"PF","req":[]}]},{"k":"E","word":"PFL","steps":[{"key":"EPFL","name":"law_LE_nil","arg":"PF","req":[]}]},{"k":"E","word":"PFP","steps":[{"key":"EPF","name":"law_FE_nil","arg":"P","req":[]},{"key":"EPFP","name":"law_PE_E","arg":"PF","req":["EPF"]}]},{"k":"E","word":"PLQ","steps":[{"key":"EPL","name":"law_LE_nil","arg":"P","req":[]},{"key":"EPLQ","name":"law_QE_E","arg":"PL","req":["EPL"]}]},{"k":"E","word":"PLF","steps":[{"key":"EPLF","name":"law_FE_nil","arg":"PL","req":[]}]},{"k":"E","word":"PLL","steps":[{"key":"EPLL","name":"law_LE_nil","arg":"PL","req":[]}]},{"k":"E","word":"PLP","steps":[{"key":"EPL","name":"law_LE_nil","arg":"P","req":[]},{"key":"EPLP","name":"law_PE_E","arg":"PL","req":["EPL"]}]},{"k":"E","word":"PPF","steps":[{"key":"EPPF","name":"law_FE_nil","arg":"PP","req":[]}]},{"k":"E","word":"PPL","steps":[{"key":"EPPL","name":"law_LE_nil","arg":"PP","req":[]}]}]},{"k":"O","old":27,"now":33,"extra":[{"k":"O","word":"DSP","steps":[{"key":"ED","name":"law_DE_nil","arg":"","req":[]},{"key":"ODS","name":"law_SO_E","arg":"D","req":["ED"]},{"key":"ODSP","name":"law_PO_O","arg":"DS","req":["ODS"]}]},{"k":"O","word":"DPS","steps":[{"key":"ED","name":"law_DE_nil","arg":"","req":[]},{"key":"EDP","name":"law_PE_E","arg":"D","req":["ED"]},{"key":"ODPS","name":"law_SO_E","arg":"DP","req":["EDP"]}]},{"k":"O","word":"FPS","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"MF","name":"law_FM_G","arg":"","req":["G"]},{"key":"EFP","name":"law_PE_M","arg":"F","req":["MF"]},{"key":"OFPS","name":"law_SO_E","arg":"FP","req":["EFP"]}]},{"k":"O","word":"LPS","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"ML","name":"law_LM_G","arg":"","req":["G"]},{"key":"ELP","name":"law_PE_M","arg":"L","req":["ML"]},{"key":"OLPS","name":"law_SO_E","arg":"LP","req":["ELP"]}]},{"k":"O","word":"PFS","steps":[{"key":"EPF","name":"law_FE_nil","arg":"P","req":[]},{"key":"OPFS","name":"law_SO_E","arg":"PF","req":["EPF"]}]},{"k":"O","word":"PLS","steps":[{"key":"EPL","name":"law_LE_nil","arg":"P","req":[]},{"key":"OPLS","name":"law_SO_E","arg":"PL","req":["EPL"]}]}]},{"k":"W","old":43,"now":46,"extra":[{"k":"W","word":"DPD","steps":[{"key":"RDP","name":"law_PR_nil","arg":"D","req":[]},{"key":"ED","name":"law_DE_nil","arg":"","req":[]},{"key":"EDP","name":"law_PE_E","arg":"D","req":["ED"]},{"key":"WDPD","name":"law_DW_RE","arg":"DP","req":["RDP","EDP"]}]},{"k":"W","word":"FPD","steps":[{"key":"RFP","name":"law_PR_nil","arg":"F","req":[]},{"key":"G","name":"r01","arg":"","req":[]},{"key":"MF","name":"law_FM_G","arg":"","req":["G"]},{"key":"EFP","name":"law_PE_M","arg":"F","req":["MF"]},{"key":"WFPD","name":"law_DW_RE","arg":"FP","req":["RFP","EFP"]}]},{"k":"W","word":"LPD","steps":[{"key":"RLP","name":"law_PR_nil","arg":"L","req":[]},{"key":"G","name":"r01","arg":"","req":[]},{"key":"ML","name":"law_LM_G","arg":"","req":["G"]},{"key":"ELP","name":"law_PE_M","arg":"L","req":["ML"]},{"key":"WLPD","name":"law_DW_RE","arg":"LP","req":["RLP","ELP"]}]}]},{"k":"C","old":137,"now":141,"extra":[{"k":"C","word":"PDF","steps":[{"key":"CPD","name":"law_DC_nil","arg":"P","req":[]},{"key":"CPDF","name":"law_FC_C","arg":"PD","req":["CPD"]}]},{"k":"C","word":"PDL","steps":[{"key":"CPD","name":"law_DC_nil","arg":"P","req":[]},{"key":"CPDL","name":"law_LC_C","arg":"PD","req":["CPD"]}]},{"k":"C","word":"PQF","steps":[{"key":"WPQ","name":"law_QW_nil","arg":"P","req":[]},{"key":"CPQF","name":"law_FC_W","arg":"PQ","req":["WPQ"]}]},{"k":"C","word":"PQL","steps":[{"key":"WPQ","name":"law_QW_nil","arg":"P","req":[]},{"key":"CPQL","name":"law_LC_W","arg":"PQ","req":["WPQ"]}]}]}],"long":{"k":"HR","old":16,"now":20,"extra":[{"k":"HR","word":"FSQP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"MF","name":"law_FM_G","arg":"","req":["G"]},{"key":"XFS","name":"law_SX_M","arg":"F","req":["MF"]},{"key":"XFSQ","name":"law_QX_X","arg":"FS","req":["XFS"]},{"key":"HFSQP","name":"law_PH_X","arg":"FSQ","req":["XFSQ"]},{"key":"RFSQP","name":"law_PR_nil","arg":"FSQ","req":[]}]},{"k":"HR","word":"FSPP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"MF","name":"law_FM_G","arg":"","req":["G"]},{"key":"XFS","name":"law_SX_M","arg":"F","req":["MF"]},{"key":"XFSP","name":"law_PX_X","arg":"FS","req":["XFS"]},{"key":"HFSPP","name":"law_PH_X","arg":"FSP","req":["XFSP"]},{"key":"RFSPP","name":"law_PR_nil","arg":"FSP","req":[]}]},{"k":"HR","word":"LSQP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"ML","name":"law_LM_G","arg":"","req":["G"]},{"key":"XLS","name":"law_SX_M","arg":"L","req":["ML"]},{"key":"XLSQ","name":"law_QX_X","arg":"LS","req":["XLS"]},{"key":"HLSQP","name":"law_PH_X","arg":"LSQ","req":["XLSQ"]},{"key":"RLSQP","name":"law_PR_nil","arg":"LSQ","req":[]}]},{"k":"HR","word":"LSPP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"ML","name":"law_LM_G","arg":"","req":["G"]},{"key":"XLS","name":"law_SX_M","arg":"L","req":["ML"]},{"key":"XLSP","name":"law_PX_X","arg":"LS","req":["XLS"]},{"key":"HLSPP","name":"law_PH_X","arg":"LSP","req":["XLSP"]},{"key":"RLSPP","name":"law_PR_nil","arg":"LSP","req":[]}]}]},"primes":[{"k":"HR","word":"FSP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"MF","name":"law_FM_G","arg":"","req":["G"]},{"key":"XFS","name":"law_SX_M","arg":"F","req":["MF"]},{"key":"HFSP","name":"law_PH_X","arg":"FS","req":["XFS"]},{"key":"RFSP","name":"law_PR_nil","arg":"FS","req":[]}]},{"k":"HR","word":"LSP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"ML","name":"law_LM_G","arg":"","req":["G"]},{"key":"XLS","name":"law_SX_M","arg":"L","req":["ML"]},{"key":"HLSP","name":"law_PH_X","arg":"LS","req":["XLS"]},{"key":"RLSP","name":"law_PR_nil","arg":"LS","req":[]}]},{"k":"HR","word":"SFSP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"GS","name":"law_SG_G","arg":"","req":["G"]},{"key":"MSF","name":"law_FM_G","arg":"S","req":["GS"]},{"key":"XSFS","name":"law_SX_M","arg":"SF","req":["MSF"]},{"key":"HSFSP","name":"law_PH_X","arg":"SFS","req":["XSFS"]},{"key":"RSFSP","name":"law_PR_nil","arg":"SFS","req":[]}]},{"k":"HR","word":"SLSP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"GS","name":"law_SG_G","arg":"","req":["G"]},{"key":"MSL","name":"law_LM_G","arg":"S","req":["GS"]},{"key":"XSLS","name":"law_SX_M","arg":"SL","req":["MSL"]},{"key":"HSLSP","name":"law_PH_X","arg":"SLS","req":["XSLS"]},{"key":"RSLSP","name":"law_PR_nil","arg":"SLS","req":[]}]},{"k":"HR","word":"DFSP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"GD","name":"law_DG_G","arg":"","req":["G"]},{"key":"MDF","name":"law_FM_G","arg":"D","req":["GD"]},{"key":"XDFS","name":"law_SX_M","arg":"DF","req":["MDF"]},{"key":"HDFSP","name":"law_PH_X","arg":"DFS","req":["XDFS"]},{"key":"RDFSP","name":"law_PR_nil","arg":"DFS","req":[]}]},{"k":"HR","word":"DLSP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"GD","name":"law_DG_G","arg":"","req":["G"]},{"key":"MDL","name":"law_LM_G","arg":"D","req":["GD"]},{"key":"XDLS","name":"law_SX_M","arg":"DL","req":["MDL"]},{"key":"HDLSP","name":"law_PH_X","arg":"DLS","req":["XDLS"]},{"key":"RDLSP","name":"law_PR_nil","arg":"DLS","req":[]}]},{"k":"HR","word":"QFSP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"GQ","name":"law_QG_G","arg":"","req":["G"]},{"key":"MQF","name":"law_FM_G","arg":"Q","req":["GQ"]},{"key":"XQFS","name":"law_SX_M","arg":"QF","req":["MQF"]},{"key":"HQFSP","name":"law_PH_X","arg":"QFS","req":["XQFS"]},{"key":"RQFSP","name":"law_PR_nil","arg":"QFS","req":[]}]},{"k":"HR","word":"QLSP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"GQ","name":"law_QG_G","arg":"","req":["G"]},{"key":"MQL","name":"law_LM_G","arg":"Q","req":["GQ"]},{"key":"XQLS","name":"law_SX_M","arg":"QL","req":["MQL"]},{"key":"HQLSP","name":"law_PH_X","arg":"QLS","req":["XQLS"]},{"key":"RQLSP","name":"law_PR_nil","arg":"QLS","req":[]}]},{"k":"HR","word":"FSQP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"MF","name":"law_FM_G","arg":"","req":["G"]},{"key":"XFS","name":"law_SX_M","arg":"F","req":["MF"]},{"key":"XFSQ","name":"law_QX_X","arg":"FS","req":["XFS"]},{"key":"HFSQP","name":"law_PH_X","arg":"FSQ","req":["XFSQ"]},{"key":"RFSQP","name":"law_PR_nil","arg":"FSQ","req":[]}]},{"k":"HR","word":"FSPP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"MF","name":"law_FM_G","arg":"","req":["G"]},{"key":"XFS","name":"law_SX_M","arg":"F","req":["MF"]},{"key":"XFSP","name":"law_PX_X","arg":"FS","req":["XFS"]},{"key":"HFSPP","name":"law_PH_X","arg":"FSP","req":["XFSP"]},{"key":"RFSPP","name":"law_PR_nil","arg":"FSP","req":[]}]},{"k":"HR","word":"FDSP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"MF","name":"law_FM_G","arg":"","req":["G"]},{"key":"MFD","name":"law_DM_M","arg":"F","req":["MF"]},{"key":"XFDS","name":"law_SX_M","arg":"FD","req":["MFD"]},{"key":"HFDSP","name":"law_PH_X","arg":"FDS","req":["XFDS"]},{"key":"RFDSP","name":"law_PR_nil","arg":"FDS","req":[]}]},{"k":"HR","word":"FQSP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"MF","name":"law_FM_G","arg":"","req":["G"]},{"key":"MFQ","name":"law_QM_M","arg":"F","req":["MF"]},{"key":"XFQS","name":"law_SX_M","arg":"FQ","req":["MFQ"]},{"key":"HFQSP","name":"law_PH_X","arg":"FQS","req":["XFQS"]},{"key":"RFQSP","name":"law_PR_nil","arg":"FQS","req":[]}]},{"k":"HR","word":"FFSP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"GF","name":"law_FG_G","arg":"","req":["G"]},{"key":"MFF","name":"law_FM_G","arg":"F","req":["GF"]},{"key":"XFFS","name":"law_SX_M","arg":"FF","req":["MFF"]},{"key":"HFFSP","name":"law_PH_X","arg":"FFS","req":["XFFS"]},{"key":"RFFSP","name":"law_PR_nil","arg":"FFS","req":[]}]},{"k":"HR","word":"FLSP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"GF","name":"law_FG_G","arg":"","req":["G"]},{"key":"MFL","name":"law_LM_G","arg":"F","req":["GF"]},{"key":"XFLS","name":"law_SX_M","arg":"FL","req":["MFL"]},{"key":"HFLSP","name":"law_PH_X","arg":"FLS","req":["XFLS"]},{"key":"RFLSP","name":"law_PR_nil","arg":"FLS","req":[]}]},{"k":"HR","word":"LSQP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"ML","name":"law_LM_G","arg":"","req":["G"]},{"key":"XLS","name":"law_SX_M","arg":"L","req":["ML"]},{"key":"XLSQ","name":"law_QX_X","arg":"LS","req":["XLS"]},{"key":"HLSQP","name":"law_PH_X","arg":"LSQ","req":["XLSQ"]},{"key":"RLSQP","name":"law_PR_nil","arg":"LSQ","req":[]}]},{"k":"HR","word":"LSPP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"ML","name":"law_LM_G","arg":"","req":["G"]},{"key":"XLS","name":"law_SX_M","arg":"L","req":["ML"]},{"key":"XLSP","name":"law_PX_X","arg":"LS","req":["XLS"]},{"key":"HLSPP","name":"law_PH_X","arg":"LSP","req":["XLSP"]},{"key":"RLSPP","name":"law_PR_nil","arg":"LSP","req":[]}]},{"k":"HR","word":"LDSP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"ML","name":"law_LM_G","arg":"","req":["G"]},{"key":"MLD","name":"law_DM_M","arg":"L","req":["ML"]},{"key":"XLDS","name":"law_SX_M","arg":"LD","req":["MLD"]},{"key":"HLDSP","name":"law_PH_X","arg":"LDS","req":["XLDS"]},{"key":"RLDSP","name":"law_PR_nil","arg":"LDS","req":[]}]},{"k":"HR","word":"LQSP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"ML","name":"law_LM_G","arg":"","req":["G"]},{"key":"MLQ","name":"law_QM_M","arg":"L","req":["ML"]},{"key":"XLQS","name":"law_SX_M","arg":"LQ","req":["MLQ"]},{"key":"HLQSP","name":"law_PH_X","arg":"LQS","req":["XLQS"]},{"key":"RLQSP","name":"law_PR_nil","arg":"LQS","req":[]}]},{"k":"HR","word":"LFSP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"GL","name":"law_LG_G","arg":"","req":["G"]},{"key":"MLF","name":"law_FM_G","arg":"L","req":["GL"]},{"key":"XLFS","name":"law_SX_M","arg":"LF","req":["MLF"]},{"key":"HLFSP","name":"law_PH_X","arg":"LFS","req":["XLFS"]},{"key":"RLFSP","name":"law_PR_nil","arg":"LFS","req":[]}]},{"k":"HR","word":"LLSP","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"GL","name":"law_LG_G","arg":"","req":["G"]},{"key":"MLL","name":"law_LM_G","arg":"L","req":["GL"]},{"key":"XLLS","name":"law_SX_M","arg":"LL","req":["MLL"]},{"key":"HLLSP","name":"law_PH_X","arg":"LLS","req":["XLLS"]},{"key":"RLLSP","name":"law_PR_nil","arg":"LLS","req":[]}]}],"squares":[{"k":"HXCW","word":"FSQ","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"GF","name":"law_FG_G","arg":"","req":["G"]},{"key":"GFS","name":"law_SG_G","arg":"F","req":["GF"]},{"key":"HFSQ","name":"law_QH_G","arg":"FS","req":["GFS"]},{"key":"MF","name":"law_FM_G","arg":"","req":["G"]},{"key":"XFS","name":"law_SX_M","arg":"F","req":["MF"]},{"key":"XFSQ","name":"law_QX_X","arg":"FS","req":["XFS"]},{"key":"CFSQ","name":"law_QC_nil","arg":"FS","req":[]},{"key":"WFSQ","name":"law_QW_nil","arg":"FS","req":[]}]},{"k":"HXCW","word":"LSQ","steps":[{"key":"G","name":"r01","arg":"","req":[]},{"key":"GL","name":"law_LG_G","arg":"","req":["G"]},{"key":"GLS","name":"law_SG_G","arg":"L","req":["GL"]},{"key":"HLSQ","name":"law_QH_G","arg":"LS","req":["GLS"]},{"key":"ML","name":"law_LM_G","arg":"","req":["G"]},{"key":"XLS","name":"law_SX_M","arg":"L","req":["ML"]},{"key":"XLSQ","name":"law_QX_X","arg":"LS","req":["XLS"]},{"key":"CLSQ","name":"law_QC_nil","arg":"LS","req":[]},{"key":"WLSQ","name":"law_QW_nil","arg":"LS","req":[]}]}]};
const $=s=>document.getElementById(s);
const names={G:'n 以上',H:'n を超える',M:'2〜n の公倍数',X:'2〜n に約数なし',R:'素数',E:'偶数',O:'奇数',W:'平方数',C:'合成数'};
const formula={'=':'t',S:'t + 1',D:'2t',Q:'t²',F:'t!',L:'L(t)',P:'P(t)'};
const action={'=':'そのまま',S:'1 を足す',D:'2 倍',Q:'二乗',F:'階乗',L:'最小公倍数',P:'最小約数'};
const conflicts={MX:'2 が約数であり、同時に約数ではないことになります。',HMR:'公倍数は偶数です。偶数の素数 2 は n を超えません。',XE:'偶数は 2 を約数に持ちます。2 は範囲内です。',HRE:'偶数の素数 2 は n を超えません。',MO:'公倍数は 2 の倍数なので偶数です。',EO:'2 で割った余りは、0 と 1 の両方にはなりません。',RW:'平方根が 1 と自身のほかに約数になるため、素数になれません。',RC:'1 と自身以外の約数があることと、ないことを両方求めています。'};
const shortcuts={law_SX_M:'d が t と t + 1 を両方割れば、差の 1 も割ってしまいます。',law_QX_X:'範囲内の d は t と互いに素なので、t² も割り切れません。',law_PH_X:'最小約数が n 以下なら、約数がないという前提に反します。',law_PX_X:'最小約数の約数は、元の数の約数でもあります。'};
const old=new Map(atlas.old),raw=new URLSearchParams(location.search);
const option=(v,s)=>new Option(s,v);
const op=$('op'),out=$('out'),family=$('family'),words=$('words');
for(const o of ops)op.add(option(o,(o==='='?'I':o)+'　'+action[o]));
let m=bit('M');
for(const p of symbols){
 out.add(option(p,p+'　'+(p==='X'?'約数なし':names[p])));
 const b=document.createElement('button'),i=document.createElement('i');
 i.textContent=p;b.value=p;b.append(i,document.createTextNode(p==='X'?'約数なし':names[p]));
 b.onclick=()=>{m^=bit(p);paint()};$('atoms').append(b);
}
let codes;
const fname=code=>code[0]==='='?'I'+code.slice(1):code;
function factText(s){return [...s].map(p=>names[p]).join('・')||'条件なし'}
function failure(q,n,y){
 switch(q){
  case 'M':{let d=2n;while(y%d===0n)d++;return d+' で割ると '+y%d+' 余ります。'}
  case 'X':return least(y)+' で割り切れます。';
  case 'G':return 'n より小さくなります。';
  case 'H':return 'n 以下です。';
  case 'O':return '結果は偶数です。';
  case 'E':return '結果は奇数です。';
  case 'W':{const k=sqrt(y);return k+'² と '+(k+1n)+'² の間にあります。'}
  case 'C':return y+' は素数です。';
  case 'R':return least(y)+' × '+y/least(y)+' なので合成数です。';
 }
}
function codeView(ref){
 if(!codes)return '検証記録を読み込んでいます。';
 const r=codes.get(ref);
 if(!r)return '公開記録に該当する定理がありません。';
 return r;
}
function setURL(key,v){
 const u=new URL(location.href);u.searchParams.set(key,v);history.replaceState(null,'',u)
}
function paint(){
 const c=op.value+out.value,k=label(m),q=c[1],o=c[0],token=fname(c)+'_'+k;
 const r=classify(atlas,c,m);
 for(const b of $('atoms').children)b.setAttribute('aria-pressed',String(!!(m&bit(b.value))));
 for(const b of $('quick').children)b.setAttribute('aria-pressed',String(b.value===token));
 $('verdict').dataset.kind=r.kind;
 $('assertion').textContent=(k||'条件なし')+'　⇒　'+formula[o]+' は '+names[q];
 const core=label(r.m),live=atlas.supported.find(z=>sub(m,z.m));
 let badge,tag,text,how;
 if(r.kind==='valid'){
  badge='成立';tag=old.has(r.ref)?'旧規則 '+old.get(r.ref):o==='='&&m&bit(q)?'入力と同じ性質':'旧表にない形';
  const examples='入力例　n = '+live.n+'、t = '+live.t+'。';
  const all=atlas.columns[c].good.filter(t=>sub(t,m)).map(x=>label(x)||'条件なし');
  text=shortcuts[r.ref]||(core?'必要な条件の一例は '+core+'（'+factText(core)+'）です。':'入力 t に追加の条件は要りません。');
  text+=' '+examples;
  how='使える最小前提は '+all.join('、')+'。下の証明では '+(core||'条件なし')+' を使います。選んだ条件から不要なものを取り除けます。';
 }else if(r.kind==='false'){
  badge='反例あり';tag='n = '+r.n+'　t = '+r.t;
  const y=terms(r.t)[o];
  text='t = '+r.t+' は入力条件を満たします。'+formula[o].replace('t',String(r.t)).replace(/^2(\d+)$/,(s,x)=>o==='D'?'2 × '+x:s)+' = '+y+'。'+failure(q,r.n,y);
  how='この入力は '+core+' をすべて満たすので、その一部だけを選んだ場合にも同じ反例が使えます。';
 }else{
  badge='前提が矛盾';tag='適用できる入力なし';text=core+' が両立しません。'+conflicts[core];
  how='この前提からは任意の結論が導けますが、規則の登録対象から外します。';
 }
 $('badge27').textContent=badge;$('tag27').textContent=tag;
 $('reason').textContent=text;$('how').textContent=how;
 $('snippet').textContent=codeView(r.ref);
 setURL('rule',token);
}
function choose(token){
 const t=/^([ISDQFLP])([GHMXREOWC])_([GHMXREOWC]*)$/.exec(token);
 if(!t){choose('SX_M');return}
 op.value=t[1]==='I'?'=':t[1];out.value=t[2];m=mask(t[3]);paint();
}
op.onchange=out.onchange=paint;
$('clear').onclick=()=>{m=0;paint()};
for(const b of $('quick').children)b.onclick=()=>choose(b.value);
$('csv').href=URL.createObjectURL(new Blob([csv(atlas)],{type:'text/csv;charset=utf-8'}));
function expr(w){
 let t='n';for(const ch of w){
 const u=t==='n'?t:'('+t+')';
 t={F:u+'!',L:'L('+t+')',P:'P('+t+')',S:t+'+1',D:'2'+u,Q:u+'²'}[ch];
 }return t;
}
const groups=[['合成平方数',atlas.squares],['素数の証明',atlas.primes],...atlas.atoms.filter(r=>r.extra.length).map(r=>['追加　'+names[r.k],r.extra])];
const map=new Map();
for(const [name,group] of groups){
 const k=group[0].k;family.add(option(k,name+'（'+group.length+'）'));map.set(k,group)
}
function draw(){
 const k=family.value,w=words.value,record=map.get(k).find(z=>z.word===w);
 setURL('path',k+'_'+w);
 const cap=k==='HR'?(atlas.long.extra.some(x=>x.word===w)?'この追加経路は '+w.slice(0,-2)+'P と常に同じ値です。':'n を超える素数が得られます。'):k==='HXCW'?'n を超え、2〜n に約数がない合成平方数です。':'旧表で導けなかった性質「'+names[k]+'」が導けます。';
 $('routeCaption').textContent=w+'　'+expr(w)+'　'+cap;
 const div=$('steps27');div.replaceChildren();div.scrollTop=0;
 for(const node of record.steps){
  const isStart=node.name==='r01',li=document.createElement(isStart?'div':'a');
  const idTag=document.createElement('b');idTag.textContent=node.key;idTag.className='key27';
  const desc=document.createElement('span');
  desc.textContent=expr(node.key.slice(1))+' は '+names[node.key[0]];
  const dep=document.createElement('small');dep.textContent=node.req.length?'根拠　'+node.req.join('、'):isStart?'出発点':'前提なし';desc.append(dep);
  const jump=document.createElement('strong');
  if(!isStart){
   const token=node.name.slice(4).replace(/_nil$/,'_');
   jump.textContent=old.has(node.name)?'規則 '+old.get(node.name)+' ›':'追加の規則 ›';
   if(!old.has(node.name))li.className='fresh';
   li.href='?rule='+token+'&path='+k+'_'+w+'#lab';
   li.onclick=e=>{if(e.metaKey||e.ctrlKey||e.shiftKey||e.altKey)return;e.preventDefault();choose(token);location.hash='lab';$('lab').scrollIntoView()};
  }
  li.append(idTag,desc,jump);div.append(li);
 }
 const refs=['cert_'+k+'_'+w];
 if(k==='HXCW'||k==='HR')refs.push('unbounded_'+(k==='HR'?'prime_':'square_')+w);
 if(k==='HR'&&atlas.long.extra.some(z=>z.word===w))refs.push('same_'+w);
 $('pathCode').textContent=refs.map(codeView).join('\n\n');
}
function list(w){
 const rows=map.get(family.value);
 words.replaceChildren(...rows.map(r=>option(r.word,r.word+'　'+expr(r.word))));
 if(rows.some(r=>r.word===w))words.value=w;
 draw();
}
family.onchange=()=>list();words.onchange=draw;
const [k,w]=(raw.get('path')||'').split('_');
if(map.has(k))family.value=k;
choose(raw.get('rule')||'SX_M');list(w);
Promise.all(['Atlas.lean','Proofs.lean','run.txt'].map(async s=>{const r=await fetch(s);if(!r.ok)throw Error(s);return r.text()})).then(([a,b,log])=>{
 const idx=new Map();
 if(!log.includes('PASS: 32256 cases; 104 proof graphs; 4 route equalities.'))throw Error('log');
 const verdicts=new Map([...log.matchAll(/^'ProofNodes\.(\w+)' (.+)$/gm)].map(m=>[m[1],m[2]]));
 for(const source of [a,b])for(const v of source.matchAll(/^theorem ((?:law_|void_|bad_|cert_|unbounded_|same_)\w+)\b[^#]+?#print axioms \1\b/gm)){
    if(verdicts.has(v[1]))idx.set(v[1],v[0]+'\n-- '+verdicts.get(v[1]));
 }
 codes=idx;paint();draw();
}).catch(()=>{$('snippet').textContent=$('pathCode').textContent='証明を読み込めません。ファイルのリンクからご確認ください。'});
})()