// SI mass properties computed by signed tetrahedron integration of AltSpice triangles (mm).
function properties({p,g},H){
 const f=g.attributes.position.array, lever=p.drive==='lever', z0=lever?H:0,x0=p.drive==='input'?p.x:0;
 let V=0,X=0,Z=0,M=0;
 for(let j=0;j<f.length;j+=9){
  const pt=k=>[f[k]-x0,f[k+1],f[k+2]-z0],a=pt(j),b=pt(j+3),c=pt(j+6);
  const d=dot(a,cross(b,c))/6;
  function second(i){return (a[i]**2+b[i]**2+c[i]**2+a[i]*b[i]+b[i]*c[i]+c[i]*a[i])/10}
  V+=d; X+=d*(a[0]+b[0]+c[0])/4; Z+=d*(a[2]+b[2]+c[2])/4;
  M+=d*(second(0)+second(lever?2:1));
 }
 const mass=p.massKg??V*p.rho*1e-9;
 if(!(V>0&&mass>0&&M>0))throw Error('質量属性 '+p.name)
 return {id:p.id,name:p.name,group:p.drive,volumeMm3:V,rhoEffective:mass*1e9/V,mass,I:M/V*mass*1e-6,cx:X/V*.001,cz:Z/V*.001};
}
function prepare(d,m){
 const rows=AltSolid.build(d),parts=rows.filter(r=>['gear','input','lever','drop'].includes(r.p.drive)).map(r=>properties(r,m.H))
 const sum=(s,k='I')=>parts.filter(p=>p.group===s).reduce((a,p)=>a+p[k],0)
 const lever=parts.filter(p=>p.group==='lever'), G=m.n===4?lever.reduce((a,p)=>a+9.80665*p.mass*p.cz,0):0;
 const spring=id=>{
  const p=d.parts.find(p=>p.id===id),pts=p.path.split(' ').map(s=>s.split(',').map(Number));
  let len=0;for(let j=1;j<pts.length;j++)len+=Math.hypot(...sub(pts[j],pts[j-1]))*.001;
  const {E,width,thick}=p.strip,k=E*width*thick**3/(12*len);
  return {len,E,width,thick,k,stressPerRad:E*thick/(2*len)};
 };
 const hair=m.n===5?spring(49):null,main=m.n===5?spring(76):null
 return {rows,parts,m:{...m,I:sum('lever'),J:sum('gear'),D:sum('input'),G,k:hair?.k||0,km:main?.k||0,hair,main,mass:sum('drop','mass')}}
}
