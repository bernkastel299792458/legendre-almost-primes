"""Assemble the frozen positive slabs established by the S8 searches."""
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent

def opt(grid,step=2,fine=2400,**kw):
    return dict(grid=grid,step=step,fine=fine,**kw)

def record(lo,hi,parameters,witness,grid=None,vector=False,**kw):
    out=dict(ends=[lo,hi],params=parameters,witness=witness)
    if grid:
        out['mix']=opt(grid,**kw)
    if vector:
        out['vector']=True
    return out

def make():
    raw=json.loads((HERE/'finite8_ray.json').read_text(encoding='utf-8-sig'))
    low=[]
    for lo,hi,t,a,b,d,g,step,f,*flags in raw:
        options=opt(g,step,f,**{n:True for n in flags if n in ('tilt','singletons','wide_tilt','rosser')})
        assert all(n in ('tilt','singletons','wide_tilt','rosser') for n in flags),flags
        low.append(dict(ends=[lo,hi],params=[t,a,b,d],options=options))
    upper=[]
    extra=HERE/'cert_build_bridge.json'
    if extra.exists():upper.extend(json.loads(extra.read_text(encoding='utf-8-sig')))
    high=( (236,237,'236',800,False),(237,240,'237',800,False),(240,244,'240',400,False),
           (244,247,'244c',400,True),(247,250,'247c',400,True),(250,254,'250b',400,True),
           (254,258,'254b',400,True),(258,265,'258',400,False))
    for lo,hi,code,g,v in high:
        upper.append(record(lo,hi,['.52','.062','.195','.25'],f'cert_build_mpath{code}.json',g,v,tilt=True,singletons=True))
    bounds=[265,268,272,279,290,306,325,339]
    for lo,hi in zip(bounds,bounds[1:]):
        upper.append(record(lo,hi,['.52','.067' if lo==265 else '.065','.19','.2' if lo==265 else '.19'],f'cert_build_path{lo}.json'))
    from cert_build_entry import covered
    components=covered([('',r) for r in low+upper])
    (HERE/'cert_build_plan.json').write_text(json.dumps(dict(low=low,upper=upper,components=components),indent=2),encoding='utf8')
    print(components)
if __name__=='__main__':make()
