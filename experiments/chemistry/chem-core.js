'use strict';
// 式の集計と、反応図鑑の正確な係数計算。反応の予測や条件推定はしない。
const Chem=(()=>{
const rows=typeof module!=='undefined'?require('./atoms.js'):ATOMS;
const elements=rows.map(([s,name,en,m,err,shells],i)=>{
 const z=i+1,p=[2,10,18,36,54,86,118].findIndex(x=>z<=x)+1;
 const col=z-[0,2,10,18,36,54,86][p-1];
 const f=p>5&&col>=3&&col<=17;
 const g=f?null:col<=2&&z!==2?col:col+[0,16,10,10,0,0,-14,-14][p];
 const cat=f?p===6?7:8:g===18?6:g===17?5:g===1&&z!==1?0:g===2?1:g>2&&g<13?2:[1,6,7,8,15,16,34].includes(z)?4:3;
 return {z,s,name,en,m,err,shells,p,g,cat,col:f?col+1:g,row:f?p+2:p}
});
const by=Object.fromEntries(elements.map(e=>[e.s,e]));
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
function normalize(str){
 return str.trim().replace(/([⁰¹²³⁴⁵⁶⁷⁸⁹]*)(⁺|⁻)$/u,(_,n,x)=>'^'+n.normalize('NFKC')+(x==='⁺'?'+':'-'))
 .replace(/[Ａ-Ｚａ-ｚ０-９₀-₉＋－（）［］＾]/g,c=>c.normalize('NFKC')).replace(/−/g,'-').replace(/[.・⋅]/g,'·');
}
function parse(str){
 const fail=msg=>{throw new Error(msg)};
 if(typeof str!=='string'||str.length>120)fail('式は120文字以内で入力してください。');
 let raw=normalize(str);
 if(!raw)fail('化学式を入れてください。水は H2O と書きます。');
 if(/\s|→|=|⇒|⇌/.test(raw))fail('空白を入れず、化学式を一つ書きます。反応式の係数は「反応図鑑」で変えられます。');
 let charge=0;
 const tag=raw.match(/(?:\^(\d*))?([+-])$/);
 if(tag){
  if(tag[1]===undefined&&/^[A-Z][a-z]?\d+[+-]$/.test(raw))fail('イオンの電荷には ^ を付けます。鉄(III)イオンは Fe^3+、分子イオンなら O2^+ のように書きます。');
  if(tag[1]&&(!/^[1-9]\d?$/.test(tag[1])))fail('電荷の大きさは1〜99で指定してください。');
  charge=Number(tag[1]||1)*(tag[2]==='+'?1:-1);
  raw=raw.slice(0,tag.index)
 }
 if(/[+^−\-]/.test(raw))fail('電荷は式末に ^2- のように書きます。物質を複数並べる入力には対応しません。');
 if(raw==='e'&&charge===-1)return{raw:'e',body:'e',unit:{},counts:{},mass:null,total:0,k:1,charge,parts:[],reduced:'',electron:true};
 const inc=(bag,s,n)=>{const v=(bag[s]||0)+n;if(!Number.isSafeInteger(v)||v>1e7)fail('個数が大きすぎます。括弧の倍率を小さくしてください。');bag[s]=v};
 let i=0;
 function number(){
  const a=i;while(/[0-9]/.test(raw[i]||''))i++;
  if(a===i)return 1;
  const v=raw.slice(a,i);
  if(v[0]==='0'||v.length>3)fail('係数と添字は1〜999の整数です。先頭の0は省きます。');
  return +v
 }
 function group(depth,stop=''){
  if(depth>8)fail('括弧は8段までです。');
  const counts={},terms=[];
  while(i<raw.length&&raw[i]!==stop&&raw[i]!=='·'){
   let c=raw[i],at=i,atom;
   if(c==='('||c==='['){
    i++;const close=c==='('?')':']';
    atom=group(depth+1,close).counts;
    if(raw[i]!==close)fail((at+1)+'文字目の '+c+' を閉じる '+close+' が必要です。');i++
   }else if(/[A-Z]/.test(c)){
    i++;if(/[a-z]/.test(raw[i]||''))c+=raw[i++];
    if(!Object.hasOwn(by,c))fail(c+' は登録されている元素記号ではありません。大文字・小文字を確認してください。');
    atom={[c]:1}
   }else if(c===')'||c===']')fail((i+1)+'文字目の閉じ括弧が対応していません。');
   else fail((i+1)+'文字目を確認してください。元素記号は英大文字で始めます。例は NaCl です。');
   const text=raw.slice(at,i),repeat=number();
   terms.push({text,repeat,atom});
   for(const [s,n]of Object.entries(atom))inc(counts,s,n*repeat)
  }
  if(!terms.length)fail('元素記号が必要です。空の括弧や中点の位置を確認してください。');
  return {counts,terms}
 }
 let k=number(),body=raw.slice(i),unit={},counts={},parts=[];
 do{
  let mult=1;
  if(parts.length){i++;mult=number()}
  const a=i,chunk=group(0);
  parts.push({mult,formula:raw.slice(a,i),...chunk});
  for(const [s,n]of Object.entries(chunk.counts))inc(unit,s,n*mult);
 }while(i<raw.length);
 const keys=Object.keys(unit),factor=Object.values(unit).reduce(gcd);
 let mass=0,total=0;
 for(const s of keys){
  inc(counts,s,unit[s]*k);total+=counts[s];
  if(!by[s].m)mass=null;
  if(mass!==null)mass+=unit[s]*Math.round(Number(by[s].m)*1e4)
 }
 const reduced=keys.map(s=>s+(unit[s]===factor?'':unit[s]/factor)).join('');
 return {raw,k,body,unit,counts,parts,total,charge,mass:mass===null?null:mass/1e4,reduced,factor}
}
// 分数のガウス・ジョルダン消去。浮動小数点を整数に丸める工程をなくす。
function G(a,b){return b?G(b,a%b):a<0n?-a:a}
const rat=(n,d=1n)=>{if(d===0n)throw Error('分母が0です');const g=G(n,d)*(d<0n?-1n:1n);return[n/g,d/g]};
const mul=([a,b],[c,d])=>rat(a*c,b*d),div=([a,b],[c,d])=>rat(a*d,b*c),sub=([a,b],[c,d])=>rat(a*d-b*c,b*d);
function balance(left,right){
 const items=[...left,...right].map(s=>parse(s));
 if(items.some(x=>x.k!==1))throw Error('係数を外した式が必要です');
 const keys=[...new Set(items.flatMap(x=>Object.keys(x.unit)))];
 if(items.some(x=>x.charge))keys.push('電荷');
 const matrix=keys.map(s=>items.map((x,i)=>(i<left.length?1:-1)*(s==='電荷'?x.charge:x.unit[s]||0)));
 const A=matrix.map(row=>row.map(n=>rat(BigInt(n)))), piv=[],w=items.length;
 for(let c=0;c<w;c++){
  let k=piv.length,r=A.findIndex((row,j)=>j>=k&&row[c][0]!==0n);
  if(r<0)continue;
  [A[k],A[r]]=[A[r],A[k]];
  A[k]=A[k].map(v=>div(v,A[k][c]));
  for(let j=0;j<A.length;j++)if(j!==k&&A[j][c][0]!==0n)
   A[j]=A[j].map((v,u)=>sub(v,mul(A[j][c],A[k][u])));
  piv.push(c)
 }
 if(w-piv.length!==1)throw Error('係数比が一つに定まりません。');
 const free=items.findIndex((_,i)=>!piv.includes(i));
 const f=items.map((_,j)=>j===free?[1n,1n]:mul([-1n,1n],A[piv.indexOf(j)][free]));
 const common=f.reduce((m,[,d])=>m*d/G(m,d),1n);
 const whole=f.map(([n,d])=>n*common/d),scale=whole.reduce(G);
 if(whole.some(n=>n<=0n||n>9007199254740991n))throw Error('正の係数比が求まりません。');
 const show=([n,d])=>String(n)+(d===1n?'':'/'+d);
 return {keys,items,matrix,solution:whole.map(n=>Number(n/scale)),piv,free,f:f.map(show),A:A.map(r=>r.map(show)),common:String(common),scale:String(scale)}
}
return {elements,by,parse,balance,normalize}
})();
if(typeof module!=='undefined')module.exports=Chem;
