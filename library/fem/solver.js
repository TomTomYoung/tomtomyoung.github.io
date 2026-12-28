// Small-strain plane stress, mm and N. No third-party library.
const FEM = (() => {
  'use strict';
  const L=80, H=20, t=4, E=70000, nu=.30;
  function dot(a,b){let s=0;for(let i=0;i<a.length;i++)s+=a[i]*b[i];return s}
  // Lower symmetric band. Only store A[i,j] where i >= j.
  function factorSolve(A,b,w){
    const n=b.length, x=b.slice();
    for(let i=0;i<n;i++){
      const start=Math.max(0,i-w);
      for(let j=start;j<=i;j++){
        let a=A[i][i-j];
        for(let k=start;k<j;k++)a-=A[i][i-k]*A[j][j-k];
        if(i===j){
          if(!(a>0))throw Error('拘束条件または要素の形を確認してください。');
          A[i][0]=Math.sqrt(a)
        } else A[i][i-j]=a/A[j][0];
      }
      for(let j=start;j<i;j++)x[i]-=A[i][i-j]*x[j];
      x[i]/=A[i][0]
    }
    for(let i=n-1;i>=0;i--){
      for(let j=i+1;j<=Math.min(i+w,n-1);j++)x[i]-=A[j][j-i]*x[j];
      x[i]/=A[i][0]
    }
    return x
  }
  function cst(points,ids){
    const [[x1,y1],[x2,y2],[x3,y3]]=ids.map(i=>points[i]);
    const det=(x2-x1)*(y3-y1)-(x3-x1)*(y2-y1);
    if(!(det>0))throw Error('要素の面積が正ではありません。');
    const a=[y2-y3,y3-y1,y1-y2].map(v=>v/det);
    const b=[x3-x2,x1-x3,x2-x1].map(v=>v/det);
    const B=[a.flatMap(c=>[c,0]),b.flatMap(c=>[0,c]),a.flatMap((c,i)=>[b[i],c])];
    const D=[[1,nu,0],[nu,1,0],[0,0,(1-nu)/2]].map(row=>row.map(v=>v*E/(1-nu*nu)));
    const DB=D.map(row=>a.concat(a).map((_,j)=>dot(row,B.map(r=>r[j]))));
    const dofs=ids.flatMap(i=>[2*i,2*i+1]);
    const K=dofs.map((_,i)=>dofs.map((_,j)=>t*det/2*(B[0][i]*DB[0][j]+B[1][i]*DB[1][j]+B[2][i]*DB[2][j])));
    return {ids,dofs,area:det/2,B,DB,K}
  }
  function plate(ny,force,axial=false){
    if(![2,4,8,16].includes(ny)||!Number.isFinite(force))throw Error('入力が範囲外です。');
    const nx=ny*4,stride=ny+1,pts=[],elements=[];
    for(let i=0;i<=nx;i++)for(let j=0;j<=ny;j++)pts.push([i*L/nx,j*H/ny]);
    for(let i=0;i<nx;i++)for(let j=0;j<ny;j++){
      const a=i*stride+j,b=a+stride,c=b+1,d=a+1;
      for(let ids of (i+j)%2?[[a,b,d],[b,c,d]]:[[a,b,c],[a,c,d]])elements.push(cst(pts,ids))
    }
    const n=2*pts.length,w=2*(stride+1)+1;
    const fixed=i=>i<2*stride&&(!axial||i%2===0||i===1);
    const A=Array.from({length:n},()=>new Float64Array(w+1)),f=new Float64Array(n);
    for(const {K,dofs} of elements)for(let a=0;a<6;a++){
      let i=dofs[a];if(fixed(i))continue;
      for(let b=0;b<6;b++){let j=dofs[b];if(!fixed(j)&&j<=i)A[i][i-j]+=K[a][b]}
    }
    for(let i=0;i<2*stride;i++)if(fixed(i))A[i][0]=1;
    // Uniform edge traction integrated against the linear edge shape functions.
    for(let j=0;j<=ny;j++)f[2*(nx*stride+j)+(axial?0:1)]=(axial?1:-1)*force/ny*((j===0||j===ny)?.5:1);
    const u=factorSolve(A,f,w),r=f.map(v=>-v);
    let energy=0,maxVM=0;
    for(let el of elements){
      const ue=el.dofs.map(i=>u[i]);
      const [sx,sy,xy]=el.DB.map(row=>dot(row,ue));
      el.stress=[sx,sy,xy];el.vm=Math.sqrt(sx*sx+sy*sy-sx*sy+3*xy*xy);
      el.strain=el.B.map(row=>dot(row,ue));
      maxVM=Math.max(maxVM,el.vm);
      const fe=el.K.map(row=>dot(row,ue));energy+=dot(ue,fe)/2;
      el.dofs.forEach((i,k)=>r[i]+=fe[k])
    }
    let rx=0,ry=0,moment=0,error=0;
    for(let i=0;i<n;i++){
      if(fixed(i)){const [x,y]=pts[i>>1];if(i%2)ry+=r[i];else rx+=r[i];moment+=r[i]*(i%2?x:H/2-y)}
      else error=Math.max(error,Math.abs(r[i]))
    }
    const tip=2*(nx*stride+ny/2);
    return {nx,ny,pts,elements,u,r,f,rx,ry,moment,error,energy,external:dot(f,u)/2,tip:u[tip+(axial?0:1)],maxVM}
  }
  // Two axial bars, node 0 clamped, traction at node 2.
  function bars(A2,P){
    const k1=E*10/50,k2=E*A2/50;
    const K=[[k1,-k1,0],[-k1,k1+k2,-k2],[0,-k2,k2]];
    const v=factorSolve([[k1+k2,0],[k2,-k2]],[0,P],1);
    const u=[0,...v],stress=[E*u[1]/50,E*(u[2]-u[1])/50];
    return {k1,k2,K,u,stress,reaction:dot(K[0],u)}
  }
  return {plate,bars,L,H,t,E,nu,cst}
})();
if(typeof module!=='undefined')module.exports=FEM;
