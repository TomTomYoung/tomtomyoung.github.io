"""3D matching-surface contact FEM. Units mm, N, rad, MPa.
Local sectors of BP-01C, elastic displacements stored separately from root motion.
Run with OPENBLAS_NUM_THREADS=1 and OMP_NUM_THREADS=1.
"""
import numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import splu
from itertools import product
from pathlib import Path
import json,sys,time
from math import pi
rad=pi/180
E,nu=2700.,.35
G=E/(2+2*nu)
lam=E*nu/(1+nu)/(1-2*nu)
C=np.diag([2*G]*3+[G]*3);C[:3,:3]+=lam
sign=np.array(list(product([-1,1],repeat=3)))
def mkB(X,q):
    # Hex8, local node ordering r,theta,z. Engineering shear.
    V=1+sign*q
    d=sign*V[:,[1,2,0]]*V[:,[2,0,1]]/8
    J=X.transpose(0,2,1)@d
    det=np.linalg.det(J)
    assert np.min(det)>1e-13
    g=d@np.linalg.inv(J)
    b=np.zeros((len(X),6,24))
    for i in range(3):
        j=(i+1)%3
        b[:,i,i::3]=g[:,:,i]
        b[:,i+3,i::3]=g[:,:,j]
        b[:,i+3,j::3]=g[:,:,i]
    return b,det
def stiffness(x,h):
    X=x[h]
    ke=np.zeros((len(X),24,24))
    vol=np.zeros(len(X))
    for q in sign/np.sqrt(3):
        B,v=mkB(X,q)
        ke+=(B.transpose(0,2,1)@C@B)*v[:,None,None]; vol+=v
    d=(3*h[:,:,None]+np.arange(3)).reshape(len(h),24).astype(np.int32)
    K=sp.coo_matrix((ke.ravel(),(np.repeat(d,24,axis=1).ravel(),np.tile(d,(1,24)).ravel())),shape=(3*len(x),)*2).tocsc()
    return K,vol
def lin(a,b,n):return np.linspace(a,b,n+1)
def cat(*a):return np.r_[tuple([b[:-1] for b in a[:-1]]+[a[-1]])]
def geom(case,n,extra=0):
    x=[]; hh=[]; root=[]; tags=[]; lut={}; pairs=[]; surfaces=[]
    def block(obj,R,T,Z,rfix=None,zfix=None):
        nodes=[]
        for r,t in product(R,T):
            L=[]
            for z in Z(t):
                k=(obj,round(float(r),9),round(float(t),9),round(float(z),9))
                if k not in lut:
                    lut[k]=len(x);x.append([r*np.cos(t*rad),r*np.sin(t*rad),z])
                    if (rfix is not None and abs(r-rfix)<1e-8) or (zfix is not None and abs(z-zfix)<1e-8):root.append(len(x)-1)
                L.append(lut[k])
            nodes.append(L)
        a=np.array(nodes).reshape(len(R),len(T),-1)
        h=np.stack([a[i:i+a.shape[0]-1,j:j+a.shape[1]-1,k:k+a.shape[2]-1] for i,j,k in product([0,1],repeat=3)],axis=-1).reshape(-1,8)
        hh.extend(h); tags.extend([obj]*len(h))
        return a
    def face(p,q,pitch,side=False):
        assert p.shape==q.shape
        X=np.array(x)[q]
        area=np.zeros(q.shape)
        a=.5*np.linalg.norm(np.cross(X[1:,1:]-X[:-1,:-1],X[:-1,1:]-X[1:,:-1]),axis=2)
        for i,j in product([0,1],repeat=2):area[i:i+a.shape[0],j:j+a.shape[1]]+=a/4
        r=np.linalg.norm(X[:,:,:2],axis=-1)
        T=np.stack([-X[:,:,1]/r,X[:,:,0]/r,np.zeros_like(r)],axis=-1)
        N=T if side else -T*(pitch/rad/r)[:,:,None]+np.array([0,0,1])
        N/=np.linalg.norm(N,axis=-1,keepdims=True)
        surfaces.append([len(pairs),*p.shape])
        for i,j in np.ndindex(*p.shape):pairs.append([p[i,j],q[i,j],*N[i,j],area[i,j],int(side)])
    m=n//2
    if case=='drive':
        # Full 60-degree tooth for both bodies, matching nodes over 0..8 deg.
        # extra=5 additionally uses a narrower sector to quantify edge sensitivity.
        Ta=cat(lin(-22+extra,0,n),lin(0,8,n),lin(8,38-extra,n))
        Tb=cat(lin(-30+extra,0,n),lin(0,8,n),lin(8,30-extra,n))
        R=lin(1.67,2.8,n)
        a=block(0,cat(lin(1.37,1.67,m),R,lin(2.8,2.84,1)),Ta,lambda t:lin(118.96,120.4-.04*abs(t-8),n),zfix=118.96)
        b=block(1,R,Tb,lambda t:lin(120.08+.04*abs(t),122,n),zfix=122)
        face(a[m:m+n+1,n:2*n+1,-1],b[:,n:2*n+1,0],.04)
    else:
        R=lin(3,3.65,n); Ra=cat(lin(2.84,3,m),R); Rb=cat(R,lin(3.65,3.85,m))
        ang={'lock':60,'guide':30,'return':90}[case]
        T=lin(ang-5,ang+5,n)
        if case=='lock':
            # The two fixed blocks share their 65 deg interface above z=117.
            a=block(0,Ra,T,lambda t:cat(lin(114.60,115.75,n),lin(115.75,117+.05*(t-65),n)),rfix=2.84)
            b=block(1,Rb,cat(lin(45-extra,55,m),T),lambda t:lin(max(116.5+.035*(t-55),117+.05*(t-65)),118.5+extra/10,n),rfix=3.85)
            c=block(1,Rb,lin(65,75+extra,m),lambda t:cat(lin(115.75+.035*(t-65),117+.035*(t-65),n),lin(117+.035*(t-65),118.5+extra/10,n)),rfix=3.85)
            face(a[m:,:,-1],b[:n+1,m:,0],.05)
            face(a[m:,-1,n:],c[:n+1,0,:n+1],0,True)
        else:
            z0=114.75 if case=='guide' else 115.75
            t0=5 if case=='guide' else 65
            shift=120-(z0+.035*(ang+5-t0))
            a=block(0,Ra,T,lambda t:lin(117.6-shift,120-shift+.05*(t-ang-5),2*n),rfix=2.84)
            b=block(1,Rb,cat(lin(ang-15-extra,ang-5,m),T,lin(ang+5,ang+15+extra,m)),lambda t:lin(z0+.035*(t-t0),z0+3.5+extra/10,n),rfix=3.85)
            face(a[m:,:,-1],b[:n+1,m:m+n+1,0],.035)
    return [np.array(v) for v in [x,hh,root,tags,pairs,surfaces]]
def build(case,n,extra=0):
    x,h,root,tags,pairs,surfaces=geom(case,n,extra)
    K,vol=stiffness(x,h)
    fixed=(3*root[:,None]+np.arange(3)).ravel()
    free=np.setdiff1d(np.arange(K.shape[0]),fixed)
    p,q=pairs[:,:2].T.astype(int);N=pairs[:,2:5]
    g0=np.sum((x[q]-x[p])*N,axis=1);g0[abs(g0)<1e-10]=0
    assert g0.min()>-1e-10
    ids=(3*pairs[:,:2,None].astype(int)+np.arange(3)).reshape(-1,6)
    B=sp.coo_matrix((np.c_[N,-N].ravel(),(np.repeat(np.arange(len(p)),6),ids.ravel())),shape=(len(p),K.shape[0])).tocsr()[:,free]
    torque=x[p,0]*N[:,1]-x[p,1]*N[:,0]
    H=np.c_[N[:,2],torque] if case=='lock' else N[:,2:3]
    if case in ("guide","return"): H=np.ones((len(p),1))
    A=K[free,:][:,free].tocsc()
    # Static condensation of both elastic bodies.
    factor=splu(A,permc_spec='MMD_AT_PLUS_A',diag_pivot_thresh=0)
    W=np.empty((len(free),len(p)))
    for j in range(0,len(p),24): W[:,j:j+24]=factor.solve(B[j:j+24].T.toarray())
    compliance=B@W
    assert np.linalg.norm(compliance-compliance.T)<1e-8
    def solve(load,save=None,tilt=0):
        ginit=g0.copy()
        if tilt:
            ginit+=(np.hypot(x[q,0],x[q,1])-3)*tilt/.65*N[:,2]
        f=np.r_[load,np.zeros(H.shape[1]-1)]
        active=(g0<1e-9)
        for it in range(80):
            Ha=H[active]
            S=np.block([[-compliance[np.ix_(active,active)],Ha],[Ha.T,np.zeros((len(f),len(f)))]])
            sol=np.linalg.solve(S,np.r_[ginit[active],f])
            d=sol[-len(f):]
            P=np.zeros(len(p));P[active]=sol[:-len(f)]
            u=np.zeros(3*len(x));u[free]=-W@P
            gap=ginit-B@u[free]-H@d
            if P.min()>-1e-9 and gap.min()>-1e-10:break
            active=(P-50*gap)>1e-10
        else:raise ValueError('active set failed')
        bal=max(abs(H.T@P-f))
        eq=max(abs(A@u[free]+B.T@P))
        energy=u@(K@u);work=d@f-P@ginit
        err=abs(work-energy)/energy
        assert bal<1e-7 and eq<1e-7 and err<1e-6
        U=u.reshape(-1,3)
        b,det=mkB(x[h],np.zeros(3))
        stress=(C@b@U[h].reshape(len(h),24,1))[:,:,0]
        vm=np.sqrt(.5*np.sum((stress[:,:3]-stress[:,[1,2,0]])**2,axis=1)+3*np.sum(stress[:,3:]**2,axis=1))
        press=P/pairs[:,5]
        out=dict(case=case,n=n,extra=extra,tilt_um=tilt*1000,nodes=len(x),elements=len(h),per_tooth_N=load,approach_um=d[0]*1000,turn_deg=d[1]/rad if len(d)>1 else 0,it=it+1,residual_N=eq,balance_N=bal,work_error=err,minGap_mm=gap.min(),minP_N=P.min(),complementarity=abs(P*gap).max(),contact_nodes=int(np.sum(P>1e-9)))
        for idx,name in enumerate(['rotor','mate']):
            mask=tags==idx; nodes=np.unique(h[mask])
            out[name+'_um']=np.linalg.norm(U[nodes],axis=1).max()*1000
            out[name+'_vm']=vm[mask].max()
            out[name+'_vm_xyz']=x[h[mask][vm[mask].argmax()]].mean(axis=0).tolist()
            order=np.argsort(vm[mask])
            out[name+'_vm99']=vm[mask][order[np.searchsorted(np.cumsum(vol[mask][order]),.99*vol[mask].sum())]]
            if len(surfaces)>idx:
                j=pairs[:,6]==idx
                out[name+'_pmax']=press[j].max()
                out[name+'_pavg']=P[j].sum()/pairs[j,5].sum()
                out[name+'_normal']=P[j].sum()
                out[name+'_area']=pairs[j,5].sum()
                out[name+'_p_xyz']=x[p[j][press[j].argmax()]].tolist()
        if save:np.savez_compressed(save,x=x,hex=h,root=root,part=tags,U=U,stress=stress,vm=vm,pairs=pairs,pressure=press,gap=gap,P=P,initial=ginit,d=d,faces=surfaces,vol=vol)
        return out
    solve.params=(compliance,H,g0,B,W,free,x,h,pairs,tags)
    return solve
if __name__=='__main__':
    cases={'lock':(3.64,3),'drive':(2.792,6),'guide':(1.862,3),'return':(1.525,3)}
    for case in sys.argv[1:] or cases:
        for n in [4,6,8,10]:
            for extra in ([0,5] if n==6 else [0]):
                st=time.time()
                solve=build(case,n,extra)
                F,count=cases[case];folder=Path('results')
                loads=[('base',F/count,0)]
                if case=='lock' and n==8:loads+=[('single',F,0),('rest',1.64/count,0),('tilt',F/count,.005)]
                if case=='drive' and n==8:loads+=[('single',F,0)]
                for label,force,tilt in loads:
                    nm=case+'_'+label+('_'+str(n))+'_'+str(extra)
                    r=solve(force,folder/(nm+'.npz') if (n>=8 and not extra) else None,tilt)
                    r['label']=label
                    (folder/(nm+'.json')).write_text(json.dumps(r,indent=1))
                    print(nm,*[round(r[k],5) for k in ['approach_um','rotor_vm','mate_vm','rotor_pmax','rotor_normal']],r['it'],round(time.time()-st,2),flush=True)
