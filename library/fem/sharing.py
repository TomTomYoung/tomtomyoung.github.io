from fem import *
import csv
# Identical local sectors coupled by the rigid motion of the hub. A height loss
# opens the inclined face by h*n_z. There is no loss of angular stop position.
def run(case,n,force,count):
 solve=build(case,n)
 co,H,g0,B,W,free,x,h,pairs,tags=solve.params
 mat=sp.block_diag([co]*count).toarray()
 R=np.tile(H,(count,1))
 f=np.r_[force,np.zeros(H.shape[1]-1)]
 for e in [0,1,2,3,5,8,10,15,20,30]:
    init=np.concatenate([g0+(e*.001*H[:,0] if j else 0.) for j in range(count)])
    active=np.ones(len(init),bool)
    for it in range(50):
        rr=R[active]
        S=np.block([[-mat[np.ix_(active,active)],rr],[rr.T,np.zeros((len(f),len(f)))]])
        sol=np.linalg.solve(S,np.r_[init[active],f])
        d=sol[-len(f):]
        P=np.zeros(len(init));P[active]=sol[:-len(f)]
        gap=init+mat@P-R@d
        if P.min()>-1e-9 and gap.min()>-1e-10:break
        # retain at least one contact of each face family when updating
        active=(P-45*gap)>1e-10
    else:raise ValueError('no convergence')
    assert np.max(abs(R.T@P-f))<1e-7
    assert max(abs(P*gap))<1.e-7
    dist=P.reshape(count,-1)@H[:,0]
    out=[]
    for pp in P.reshape(count,-1):
        u=np.zeros(3*len(x));u[free]=-W@pp
        b,det=mkB(x[h],np.zeros(3))
        stress=(C@b@u.reshape(-1,3)[h].reshape(len(h),24,1))[:,:,0]
        vm=np.sqrt(.5*np.sum((stress[:,:3]-stress[:,[1,2,0]])**2,axis=1)+3*np.sum(stress[:,3:]**2,axis=1))
        out.append([vm[tags==0].max(),vm[tags==1].max(),(pp/pairs[:,5]).max()])
    yield [case,force,count,e,d[0]*1e3,dist[0],dist[1],dist[0]/force,*np.max(out,axis=0),gap.min(),P.min(),max(abs(R.T@P-f))]
with open('results/sharing.csv','w') as f:
 w=csv.writer(f)
 w.writerow('case,F_total_N,count,other_recess_um,approach_um,first_N,other_N,first_fraction,rotor_vm,mate_vm,pmax,minGap_mm,minForce_N,balance_N'.split(','))
 for args in [('lock',8,3.64,3),('lock',8,1.64,3),('drive',8,2.792,6)]:
    for row in run(*args): w.writerow(row);print(row,flush=True)
