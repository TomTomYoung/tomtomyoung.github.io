import {label,sub} from './search.mjs';
export function lookup(z,c,m){
 const dead=z.vac.find(k=>sub(k,m));
 if(dead!==undefined)return {kind:'void',m:dead,file:'Base',ref:'void_'+label(dead)};
 const v=z.pair[c].find(k=>sub(k,m));
 if(v!==undefined)return {kind:z.basic[c].some(k=>sub(k,m))?'one':'pair',m:v,file:'Forward',ref:'via_'+c+'_'+(label(v)||'nil')};
 const x=z.extra[c].find(s=>sub(s.m,m));if(x)return x;
 const f=z.bad[c].find(s=>sub(m,s.m));if(f)return {kind:'bad',...f};
 return {kind:'open',file:'',ref:''};
}
export const csvHead='first,second,third,goal,premises,status,lean_file,theorem,certificate_premises,n,t\n';
export function csvLine(c,m,e){
 return [...c,label(m),e.kind,e.file?e.file+'.lean':'',e.ref,label(e.m||0),e.n??'',e.t??''].join(',')+'\n';
}
