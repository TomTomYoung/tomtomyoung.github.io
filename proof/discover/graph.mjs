import {mask,label,ops,bit,id,sub} from './search.mjs';
export const targets=['H','HE','HO','HR','HRE','HRO','HC','HCE','HCO','HW','HWE','HWO','HXCW'];
export const learned=a=>Object.entries(a.columns).flatMap(([c,z])=>z.good.filter(m=>c[0]!=='='||!(m&bit(c[1]))).map(m=>({op:c[0],pre:label(m),q:c[1],name:id(c,m)})));
export function baseline(old,hidden=[]){
  return old.flatMap(([op,p,q],i)=>op==='@'||hidden.includes(i+1)?[]:[{op,pre:label(mask(p)),q,name:id(op+q,mask(p))}]);
}
export function grow(rules,depth=3,goals=targets){
  // Layer by word length. Same-word rules can form cycles, so never recurse
  // backwards from an unproved goal. Every insertion has earlier parents.
  const data=new Map(), proofs=Object.fromEntries(goals.map(k=>[k,[]]));
  let layer=[''];
  for(let i=0;i<=depth;i++){
    for(const word of layer){
      const here=new Map();
      data.set(word,here);
      if(!word)here.set('G',{key:'G',name:'r01',arg:'',req:[]});
      let changed=true;
      while(changed){
        changed=false;
        for(const {op,pre,q,name} of rules){
          if(here.has(q)||(op!=='='&&op!==word.slice(-1)))continue;
          const arg=op==='='?word:word.slice(0,-1);
          if(![...pre].every(p=>data.get(arg).has(p)))continue;
          here.set(q,{key:q+word,name,arg,req:[...pre].map(p=>p+arg)});
          changed=true;
        }
      }
      for(const k of goals){
        if(![...k].every(p=>here.has(p)))continue;
        const done=new Set(),steps=[];
        function visit(key){
          if(done.has(key))return;
          const node=data.get(key.slice(1)).get(key[0]);
          node.req.forEach(visit);
          done.add(key);steps.push(node);
        }
        for(const p of k)visit(p+word);
        proofs[k].push({k,word,steps});
      }
    }
    layer=layer.flatMap(w=>[...ops.slice(1)].map(o=>w+o));
  }
  return proofs;
}
export function compare(a,old){
  // This is the first point at which old triples are used.
  const rules=learned(a),prev=baseline(old);
  const matched=prev.filter(o=>rules.some(x=>x.name===o.name));
  const more=rules.filter(o=>!matched.some(x=>x.name===o.name));
  const before=grow(prev),ablation=grow(baseline(old,[14,15])),after=grow(rules);
  const words=r=>r.map(x=>x.word),diff={};
  for(const k of targets){
    const from=words(before[k]),to=words(after[k]);
    if(!from.every(x=>to.includes(x)))throw Error('A previous proof was lost');
    diff[k]={before:from.length,cut:ablation[k].length,after:to.length,added:to.filter(w=>!from.includes(w))};
  }
  return {matches:matched.length,more:more.length,count:rules.length,diff,after};
}
export function delta(a,old){
  const groups=[...('GHMXREOWC')];
  const pre=baseline(old),post=learned(a);
  const u=grow(pre,3,groups),v=grow(post,3,groups);
  const p=grow(pre,4,['HR']),q=grow(post,4,['HR']);
  const rows=(x,y,k)=>{
    const prev=new Set(x[k].map(z=>z.word)), now=new Set(y[k].map(z=>z.word));
    if([...prev].some(w=>!now.has(w)))throw Error('Lost fact');
    return {k,old:prev.size,now:now.size,extra:y[k].filter(z=>!prev.has(z.word))};
  };
  return {atoms:groups.map(k=>rows(u,v,k)),long:rows(p,q,'HR'),longPaths:q.HR};
}
