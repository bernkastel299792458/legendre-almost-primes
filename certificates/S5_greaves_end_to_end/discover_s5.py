"""Discover variable-width q cells as a shortest path, then replay the rational witness."""
import argparse
import json
from types import SimpleNamespace
from pathlib import Path
from engine_s5 import compute, Q, ctx, positive_select,base_buchstab
from replay_s5 import replay

def discover(L,stop,tau,a,b,grids,pgrid=200,root_gap=10):
    base=Q(1,2)-Q(root_gap,L)
    mark=Q(1,2)-Q(10,L)
    H=Q(1,2)-Q(3,L)
    pos=positive_select(tau,L,a,b,1600,base,mark,120)
    _,_,_,rp=base_buchstab(tau,L,b,base,Q('.15'),1600,details=True)
    data=dict(exponents=list(map(str,[tau,a,b,base,mark,H])),grids=[pgrid,2400,1600,120,1600],
              root=rp,marked=pos['marked_plan'])
    options=[]
    for qgrid in grids:
        params=SimpleNamespace(tau=tau,a=a,b=b,Tbase=base,Tpos=mark,H=H,qgrid=qgrid,positive_grid=1600,
                pgrid=pgrid,fine_grid=2400,direct_only=False,shortlist=3,root=root_gap,mark=10,pair=3,csv=None)
        _,rows=compute(params,L,stop)
        options.extend(rows)
    distance={b:0.}
    parent={}
    for row in sorted(options,key=lambda x:(Q(x[2]),Q(x[1]))):
        _,start,end,kind,T,r,*diagnostic=row
        start,end=Q(start),Q(end)
        score=distance[start]+sum(diagnostic)
        if score<distance.get(end,float('inf')):
            distance[end]=score
            parent[end]=(start,kind,T)
    curr=max(distance)
    path=[]
    while curr>b:
        prev,kind,T=parent[curr]
        path.append([str(curr),kind,T])
        curr=prev
    data['rows']=path[::-1]
    return data

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('L',type=int)
    p.add_argument('out')
    p.add_argument('--stop',type=int)
    for name,default in [('tau','.534'),('a','.095'),('b','.186')]:
        p.add_argument('--'+name,type=Q,default=Q(default))
    p.add_argument('--grids',type=int,nargs='+',default=[120,240,480])
    p.add_argument('--root-gap',type=int,default=10)
    p.add_argument('--pgrid',type=int,default=200)
    args=p.parse_args()
    ctx.prec=144
    data=discover(args.L,args.stop,args.tau,args.a,args.b,args.grids,args.pgrid,args.root_gap)
    Path(args.out).write_text(json.dumps(data,separators=(',',':')),encoding='utf8')
    replay(data,args.L,args.stop)
