"""Full prism, small-strain 3-D elasticity. Units N, mm, MPa.
Usage (in fem): OPENBLAS_NUM_THREADS=1 python contact.py 3 catch 0 work
"""
import sys,json,time,math
from pathlib import Path
import numpy as np
import scipy.sparse as sp
from scipy.spatial import ConvexHull
import gmsh
from cvxopt import cholmod, spmatrix, matrix

materials=[(110000.,.34),(3000.,.35)]
levels=[(.32,1.85),(.16,1.35),(.08,.97),(.04,.72),(.02,.62),(.01,.56)]
def mesh(X,coarse,step,kind):
    # Two polygonal ends joined by ruled planar faces.
    gmsh.initialize()
    gmsh.option.setNumber('General.Terminal',0)
    gmsh.option.setNumber('General.NumThreads',1)
    gmsh.model.add('clock')
    geo=gmsh.model.geo
    pts=[geo.addPoint(*p) for p in X]
    lines={}
    def edge(i,j):
        if (j,i) in lines:return -lines[j,i]
        if (i,j) not in lines:lines[i,j]=geo.addLine(pts[i],pts[j])
        return lines[i,j]
    r=len(X)//2
    ends=[list(range(r)),list(range(2*r-1,r-1,-1))]
    loops=ends+[[(i+1)%r,i,i+r,(i+1)%r+r] for i in range(r)]
    F=[geo.addPlaneSurface([geo.addCurveLoop([edge(i,j) for i,j in zip(ll,ll[1:]+ll[:1])])]) for ll in loops]
    geo.addVolume([geo.addSurfaceLoop(F)])
    geo.synchronize()
    field=gmsh.model.mesh.field
    d=field.add('MathEval')
    field.setString(d,'F',f'{step} + 0.25*Max(0,sqrt(x*x+y*y+z*z)-{3*step})')
    field.setAsBackgroundMesh(d)
    for k,v in [('MeshSizeMax',coarse),('MeshSizeExtendFromBoundary',0),('MeshSizeFromPoints',0),('MeshSizeFromCurvature',0),('Algorithm3D',1),('Optimize',1),('OptimizeThreshold',.45)]:
        gmsh.option.setNumber('Mesh.'+k,v)
    gmsh.model.mesh.generate(3)
    tags,xyz,_=gmsh.model.mesh.getNodes()
    v=xyz.reshape(-1,3)
    ids=np.full(tags.max()+1,-1,dtype=np.int32);ids[tags]=np.arange(len(v))
    tet=ids[gmsh.model.mesh.getElementsByType(4)[1].reshape(-1,4)]
    surf=ids[gmsh.model.mesh.getElementsByType(2)[1].reshape(-1,3)]
    root=F[2]
    fixed=np.unique(ids[gmsh.model.mesh.getElementsByType(2,root)[1]])
    gmsh.finalize()
    assert len(tet) and tet.min()>=0 and surf.min()>=0
    return v,tet,surf,fixed

class Body:
    def __init__(self,X,coarse,step,kind):
        v,t,surf,fixed=mesh(X,coarse,step,kind)
        self.v,self.t,self.surf,self.fixed=v,t,surf,fixed
        pts=v[t]
        self.c=pts.mean(axis=1)
        J=pts[:,1:]-pts[:,0,None,:]
        vol=self.vol=np.linalg.det(J)/6
        self.vErr=abs(vol.sum()/ConvexHull(X).volume-1)
        assert vol.min()>0 and self.vErr<1e-7
        assert len(fixed)>2
        self.scale=step
        dN=np.linalg.inv(J).transpose(0,2,1)
        self.dN=np.concatenate([-dN.sum(axis=1,keepdims=True),dN],axis=1)
        E,nu=materials[kind]
        self.lam=E*nu/((1+nu)*(1-2*nu));self.G=E/(2*(1+nu))
        # K_ia,jb = V (lambda N_i,a N_j,b + G N_i,b N_j,a + G delta_ab grad_i.grad_j)
        d=self.dN
        K=np.einsum('kia,kjb->kiajb',d,d)*self.lam
        K+=np.einsum('kib,kja->kiajb',d,d)*self.G
        K+=np.einsum('kij,ab->kiajb',d@d.transpose(0,2,1),np.eye(3)*self.G)
        K*=vol[:,None,None,None,None]
        dof=(3*t[:,:,None]+np.arange(3)).reshape(-1,12)
        self.K=sp.coo_matrix((K.ravel(),(np.repeat(dof,12),np.tile(dof,(1,12)).ravel())),shape=(3*len(v),)*2).tocsc()
        # Independent 3D affine patch test: K u must equal integrated face tractions.
        D=np.array([[.9,.18,.33],[-.25,-.6,.17],[.4,-.1,.28]])/1000
        sigma=self.lam*np.trace(D)*np.eye(3)+self.G*(D+D.T)
        xx,yy,zz=v[surf].transpose(1,0,2)
        areas=.5*np.cross(yy-xx,zz-xx)
        areas*=np.sign(np.sum((xx-v.mean(axis=0))*areas,axis=1))[:,None]
        tr=np.zeros_like(v)
        np.add.at(tr,surf.ravel(),np.repeat(areas@sigma.T/3,3,axis=0))
        self.patchTest=np.linalg.norm(self.K@(v@D.T).ravel()-tr.ravel())/np.linalg.norm(tr)
        assert self.patchTest<1e-8
        self.free=np.flatnonzero(np.repeat(~np.isin(np.arange(len(v)),fixed),3))
        self.Kf=sp.tril(self.K[self.free][:,self.free]).tocoo()
        k=self.Kf;self.matrix=spmatrix(k.data,k.row,k.col,k.shape)
        self.fac=cholmod.symbolic(self.matrix);cholmod.numeric(self.matrix,self.fac)
    def solve(self,rhs):
        f=matrix(np.asfortranarray(rhs[self.free]))
        cholmod.solve(self.fac,f)
        out=np.zeros_like(rhs);out[self.free]=np.asarray(f).reshape(out[self.free].shape)
        return out
    def stress(self,u):
        eu=u.reshape(-1,3)[self.t]
        g=eu.transpose(0,2,1)@self.dN
        eps=.5*(g+g.transpose(0,2,1))
        sig=2*self.G*eps+self.lam*eps.trace(axis1=1,axis2=2)[:,None,None]*np.eye(3)
        dev=sig-sig.trace(axis1=1,axis2=2)[:,None,None]*np.eye(3)/3
        vm=np.sqrt(1.5*np.sum(dev*dev,axis=(1,2)))
        return sig,vm
    def metrics(self,u,f,scale):
        sig,vm=self.stress(u)
        patch=np.linalg.norm(self.c,axis=1)<1.5*scale
        shell=patch & (np.linalg.norm(self.c,axis=1)>=.6*scale)
        assert np.any(shell)
        shellRms=np.sqrt((self.vol[shell]@vm[shell]**2)/self.vol[shell].sum())
        # A section independent of the high local pressure at the sharp tip.
        w=self.vol[patch]
        internal=self.K@u
        reaction=internal.reshape(-1,3)[self.fixed].sum(axis=0)
        applied=f.reshape(-1,3).sum(axis=0)
        return dict(nodes=len(self.v),elements=len(vm),volume=self.vol.sum(),volErr=self.vErr,
         shellRms=shellRms,patchTest=self.patchTest,rms=np.sqrt(w@(vm[patch]**2)/w.sum()),patchVolume=w.sum(),vm=vm.max(),localVM=vm[patch].max(),
         eqStrain=vm.max()/(3*self.G),uMax=np.linalg.norm(u.reshape(-1,3),axis=1).max(),
         energy=.5*float(u@internal),reaction=reaction.tolist(),
         balance=np.linalg.norm(reaction+applied)/np.linalg.norm(applied),
         residual=np.linalg.norm((internal-f)[self.free])/np.linalg.norm(f))
def contact(A,B,scale):
    # Local axes: tangent down the pallet, tooth width, outward contact normal
    # from tooth to pallet. Use full tooth surface on the visible side.
    eps=1e-7*scale
    fa=A.surf.copy()
    a,b,c=A.v[fa].transpose(1,0,2)
    normals=np.cross(b-a,c-a)/2
    normals*=np.sign(((a-A.v.mean(axis=0))*normals).sum(axis=1))[:,None]
    area=np.zeros(len(A.v))
    np.add.at(area,fa.ravel(),np.repeat(np.maximum(normals[:,2],0)/3,3))
    fb=B.surf[(abs(B.v[B.surf,2])<eps).all(axis=1)]
    assert len(fb)>0
    # Project each candidate to an actual surface triangle using barycentric coordinates.
    F=B.v[fb,:2]
    inv=np.linalg.inv(F[:,1:]-F[:,0,None])
    ids=[];tris=[];weights=[]
    for j in np.flatnonzero((area>1e-15)&(A.v[:,2]>-1.6*scale)):
        uv=np.einsum('ni,nij->nj',A.v[j,:2]-F[:,0],inv)
        w=np.column_stack([1-uv.sum(axis=1),uv])
        k=np.argmax(w.min(axis=1))
        if w[k].min()>=-1e-8:
            ids.append(j);tris.append(fb[k]);weights.append(w[k])
    ids=np.array(ids,dtype=int);tris=np.array(tris);weights=np.array(weights)
    gaps=-A.v[ids,2]
    assert abs(gaps.min())<eps and np.max(abs(np.einsum('ij,ijk->ik',weights,B.v[tris])[:,:2]-A.v[ids,:2]))<eps
    gaps[np.abs(gaps)<eps]=0
    ra=sp.csr_matrix((-np.ones(len(ids)),(np.arange(len(ids)),ids)),shape=(len(ids),len(A.v)))
    rb=sp.csr_matrix((weights.ravel(),(np.repeat(np.arange(len(ids)),3),tris.ravel())),shape=(len(ids),len(B.v)))
    return gaps,area[ids],ids,[ra,rb]
class Coupling:
    # Condense only the influence columns demanded by the active set. No penalty stiffness.
    def __init__(self,bodies,geom,direction):
        self.body=bodies
        self.gaps,self.area,self.ids,H=geom
        self.load=[sp.kron(a,direction[None,:],format='csr') for a in H]
        self.H=H
        self.influence={}
    def fill(self,active):
        add=[i for i in active if i not in self.influence]
        if add:
            C=0.
            for b,h,l in zip(self.body,self.H,self.load):
                u=b.solve(l[add].T.toarray())
                C=C+h@u[2::3]
            for j,col in enumerate(add):self.influence[col]=C[:,j]
    def at(self,total,init=None):
        active=[int(np.argmin(self.gaps))] if init is None else list(init)
        for it in range(300):
            self.fill(active)
            C=np.stack([self.influence[j] for j in active],axis=1)
            n=len(active)
            matrix=np.block([[C[active],-np.ones((n,1))],[np.ones((1,n)),np.zeros((1,1))]])
            out=np.linalg.solve(matrix,np.r_[-self.gaps[active],total])
            p,d=out[:-1],out[-1]
            if p.min() < -total*1e-10:
                active.pop(np.argmin(p));continue
            g=self.gaps+C@p-d
            if g.min() < -max(1e-11,abs(d)*1e-9):
                assert np.argmin(g) not in active
                active.append(int(np.argmin(g)));continue
            assert d>0
            return active,p,d,g
        raise ValueError('active set did not converge')
    def impact(self,energy):
        # Frictionless fixed-pose normal compression only. In a conservative system
        # strain energy = p^T C p / 2 = p^T (delta - g0) / 2.
        def work(r):return .5*r[1]@(r[2]-self.gaps[r[0]])
        lo=0.;hi=1.;r=self.at(hi)
        while work(r)<energy:
            lo=hi;hi*=2;r=self.at(hi,r[0])
        for _ in range(38):
            mid=(hi+lo)/2;r=self.at(mid,r[0])
            if work(r)>energy:hi=mid
            else:lo=mid
        assert abs(work(r)/energy-1)<1e-7
        return r
    def output(self,r,scale,stem,save):
        active,p,d,g=r
        total=p.sum()
        pressure=p/self.area[active]
        info=dict(F=total,delta=d,active=len(active),candidates=len(g),area=self.area[active].sum(),pMax=pressure.max(),
            pMean=total/self.area[active].sum(),gapError=abs(min(0.,g.min())),compErr=abs(g[active]).max(),pMin=p.min())
        states={}
        for name,b,l in zip(['tooth','pallet'],self.body,self.load):
            f=l[active].T@p;u=b.solve(f)
            info[name]=b.metrics(u,f,scale)
            assert info[name]['balance']<1e-6 and info[name]['residual']<1e-6
            if save:
                sig,vm=b.stress(u)
                st={name+'_'+k:v for k,v in dict(x=b.v,tet=b.t,u=u.reshape(-1,3),stress=sig,vm=vm,root=b.fixed,skin=b.surf).items()}
                states.update(st)
        # Check the work of the projected contact forces (including shear)
        # against 2 x total strain energy, with fixed support displacement.
        info['workError']=abs((sum((l[active].T@p)@b.solve(l[active].T@p) for l,b in zip(self.load,self.body)) /
            (2*sum(info[k]['energy'] for k in ['tooth','pallet'])))-1)
        assert info['workError']<1e-7
        if save:np.savez_compressed(stem+'.npz',**states,contactNode=self.ids[active],normalForce=p,pressure=pressure,area=self.area[active])
        return info
def run(n,case,level,work):
    data=json.loads((Path(__file__).resolve().parent/f'../h0{n}/loads.json').read_text())
    f=data['cases'][case];scale=data['scale']
    angle=f['alpha'];c,s=math.cos(angle),math.sin(angle)
    R=np.array([[s,0,-c],[0,1,0],[c,0,s]])
    X=[(np.array(f[a])-f['point'])@R.T for a in ('tooth','pallet')]
    assert max(X[0][:,2])<1e-7 and min(X[1][:,2])>-1e-7
    h,big=levels[level];start=time.time()
    bodies=[Body(x,big*scale,h*scale,i) for i,x in enumerate(X)]
    print(case,level,[(len(b.v),len(b.t)) for b in bodies],round(time.time()-start,2),flush=True)
    geo=contact(*bodies,scale)
    def record(name,solver,state):
        dest=str(Path(work)/f'{name}{level}')
        out=solver.output(state,scale,dest,level==len(levels)-1)
        out.update(h=h*scale,materials=materials,case=name,level=level)
        Path(dest+'.json').write_text(json.dumps(out,indent=1)+'\n')
        print(name,level,*(format(x,'.5g') for x in [out['F'],out['delta'],out['active'],out['pMax'],out['tooth']['rms'],out['pallet']['rms'],out['pallet']['vm']]),'time',round(time.time()-start,2),flush=True)
    direction=np.array([0.,0.,1.])-data['mu']*(R@f['tangent'])
    assert abs(direction[2]-1)<1e-8
    solver=Coupling(bodies,geo,direction)
    record(case,solver,solver.at(f['force']))
    if case=='catch':
        impact=Coupling(bodies,geo,np.array([0.,0.,1.]))
        record('impact',impact,impact.impact(data['impact']['energyNmm']))
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2],int(sys.argv[3]),sys.argv[4])
