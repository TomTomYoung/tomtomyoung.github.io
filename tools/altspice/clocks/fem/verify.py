import numpy as np, json, sys
from pathlib import Path
if __name__=="__main__":
    n=int(sys.argv[1])
    base=Path(__file__).resolve().parent/f'../h0{n}'
    loads=json.loads((base/'loads.json').read_text())
    res=json.loads((base/'fem-results.json').read_text())
    sc=loads['scale']
    residual=[]
    for name,series in res.items():
        cfg=loads['cases'][name if name!='impact' else 'catch']
        for a in series:
            assert a['gapError']<1e-9 and a['compErr']<1e-9 and a['pMin']>=0
            if name!='impact':assert abs(a['F']/cfg['force']-1)<1e-9
            else:assert abs((a['tooth']['energy']+a['pallet']['energy'])/loads['impact']['energyNmm']-1)<1e-8
            for key in ['tooth','pallet']:
                r=a[key]
                assert r['volErr']<1e-8 and r['patchTest']<1e-8
                expected=570*sc**3 if key=='tooth' else 2*loads['a']*loads['L']*14*sc
                assert abs(r['volume']/expected-1)<1e-8
                residual.extend([r['balance'],r['residual'],r['patchTest']])
        j=series[-1];data=np.load(Path(sys.argv[2])/f'{name}5.npz')
        for part in ['tooth','pallet']:
            # Cross-check von Mises from the three principal stresses of every element.
            p=np.linalg.eigvalsh(data[part+'_stress'])
            vm=np.sqrt(.5*((p-np.roll(p,1,axis=1))**2).sum(axis=1))
            assert np.allclose(vm,data[part+'_vm'],atol=1e-9)
            assert np.allclose(np.max(vm),j[part]['vm'])
            assert np.max(abs(data[part+'_u'][data[part+'_root']]))==0
        assert np.max(abs(data['normalForce']/data['area']-data['pressure']))<1e-7
    print(n,'validated',len(res)*len(res['catch']),'cases; maximum balance, equation or patch error',max(residual))
