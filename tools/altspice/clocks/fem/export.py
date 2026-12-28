"""Export surface triangles with their owning element's unsmoothed stress."""
from pathlib import Path
import csv,sys,json,struct
import numpy as np
from contact import levels
n=int(sys.argv[1]);src=Path(sys.argv[2])
folder=Path(__file__).resolve().parent/f'../h0{n}'
stats={}
with (folder/'fem-pressure.csv').open('w',newline='') as ff:
    writer=csv.writer(ff,lineterminator="\n")
    writer.writerow(['case','tooth_node','long_mm','width_mm','normal_mm','force_N','nodal_area_mm2','pressure_MPa'])
    for name in ('catch','inner','center','high','impact'):
        stats[name]=[json.loads((src/f'{name}{i}.json').read_text()) for i in range(len(levels))]
        data=np.load(src/f'{name}{len(levels)-1}.npz')
        d=stats[name][-1]
        assert abs(data['normalForce'].sum()-d['F'])<1e-8
        assert data['normalForce'].min()>0
        assert np.allclose(data['normalForce'],data['area']*data['pressure'])
        for i,node in enumerate(data['contactNode']):
            writer.writerow([name,node,*data['tooth_x'][node],data['normalForce'][i],data['area'][i],data['pressure'][i]])
        with (folder/f'fem-{name}.bin').open('wb') as stream:
            for key in ['tooth','pallet']:
                v=data[key+'_x'];t=data[key+'_tet'];vm=data[key+'_vm']
                face=data[key+'_skin'].copy()
                owners={tuple(sorted(f)):None for f in face}
                for j,tet in enumerate(t):
                    for k in range(4):
                        f=tuple(sorted(tet[np.arange(4)!=k]))
                        if f in owners:owners[f]=j
                ids=[owners[tuple(sorted(f))] for f in face]
                assert None not in ids
                p,q,r=v[face].transpose(1,0,2)
                rev=np.sum(np.cross(q-p,r-p)*(p-v.mean(axis=0)),axis=1)<0
                face[rev]=face[rev,::-1]
                nodes,idx=np.unique(face.ravel(),return_inverse=True)
                assert len(nodes)<65535
                stream.write(struct.pack('<II',len(nodes),len(face)))
                stream.write(v[nodes].astype('<f4').tobytes())
                stream.write(idx.astype('<u2').tobytes())
                if stream.tell()%4:stream.write(b'\0\0')
                stream.write(vm[ids].astype('<f4').tobytes())
            nodes=data['contactNode']
            stream.write(struct.pack('<I',len(nodes)))
            stream.write(np.c_[data['tooth_x'][nodes],data['pressure'],data['normalForce']].astype('<f4').tobytes())
        print(name,*(round(v,7) for v in [d['F'],d['pMax'],d['tooth']['rms'],d['pallet']['rms'],d['tooth']['eqStrain'],d['pallet']['eqStrain']]))
(folder/'fem-results.json').write_text(json.dumps(stats,ensure_ascii=False,separators=(',',':'))+'\n')
