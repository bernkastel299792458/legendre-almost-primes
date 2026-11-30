"""Finite shape discovery on fixed joint-square rows (float objective only)."""
from collections import defaultdict
import argparse,csv,json
from main_s5 import *
from pair_s5 import pair_kernel
import numpy as np
from scipy.optimize import minimize_scalar

def fit(tau,L,a,b,path,step=400):
    ctx.prec=144
    U,V,W=weight_params(tau)
    ell=tau*L
    H=Q(1,2)-Q(3,L)
    T=Q(1,2)-Q(10,L)
    stop=L+10
    with open(path,encoding='utf-8-sig') as data:
        if path.endswith('.json'):
            plan=json.load(data)
            edges=[b]+[Q(row[0]) for row in plan['rows']]
            rows=[dict(t=t,t1=t1,kind=row[1],T=Q(row[2]),r=(Q(row[2])/tau-t1)/2) for t,t1,row in zip(edges,edges[1:],plan['rows'])]
        else:
            rows=[dict(kind=row['type'],**{k:Q(v) for k,v in row.items() if k in ('T','r','t','t1')}) for row in csv.DictReader(data)]
    pgrid=mesh(a,b,step)
    up=np.array(list(map(float,pgrid)))
    pp=(up[:-1]+up[1:])/2
    flux=np.log(up[1:]/up[:-1])
    reward=np.array([float(lower(b,T/tau-v,ell)) for v in pgrid[1:]])
    cut=np.zeros((len(reward),len(rows)))
    slope=np.zeros_like(cut)
    for j,row in enumerate(rows):
        t,t1,r = row['t'],row['t1'],row['r']
        isrosser=row['kind'].startswith('Rosser')
        if isrosser:
            sigma=row['T']/tau-t1
            c=min(sigma,max(a,min(t,(1-t1)/2)))
            ratio=Q(row['kind'][6:]) if len(row['kind'])>6 else 1
            c=min(a+ratio*(c-a),sigma/3)
        else:
            c=min(t,r,(1-t1)/2)
            g,d=gram(r,c,ell)
        C=float(W-s5_weight(t1,U,V))
        qs=math.log(float(t1/t))
        for i,(u,v) in enumerate(zip(pgrid,pgrid[1:])):
            if v>c:
                continue
            lam=arb(0) if isrosser else singleton(u,r,c,ell,g,d)
            if H/tau-t1-v<=0:
                continue
            m,e=pair_kernel(t,t1,v,ell,tau,H,stop)
            cut[i,j]=C*float(lam)**2
            slope[i,j]=qs*float(m+e)
    def score(w):
        return np.sum(flux*(reward*w-np.sum(slope*np.maximum(0,w[:,None]-cut),axis=1)))
    best=[]
    for i,p in enumerate(pp):
        ix=np.argsort(cut[i,:])
        cum=np.cumsum(slope[i,ix])
        k=np.searchsorted(cum,reward[i])
        best.append(min(p-float(V),cut[i,ix[k]] if k<len(ix) else 1))
    best=np.array(best)
    K0=float(9*(U-Q(1,3)))
    def power(k,j=2):
        return np.minimum(pp-float(V),k*pp**j)
    default=score(power(K0))
    print("theoretical-opt minus default",score(best)-default,"K0",K0)
    for j in (1.3,1.5,1.7,2,2.2,2.4,2.6,2.8,3):
        fit=minimize_scalar(lambda k:-score(power(k,j)),bounds=(0,80),method="bounded")
        print("j, K, increase",j,fit.x,-fit.fun-default)
    for i in range(0,len(best),max(1,len(best)//12)):
        print("p, default, optimal",pp[i],power(K0)[i],best[i])

if __name__=='__main__':
    ps=argparse.ArgumentParser()
    ps.add_argument('L',type=int)
    ps.add_argument('tau',type=Q)
    ps.add_argument('a',type=Q)
    ps.add_argument('b',type=Q)
    ps.add_argument('csv')
    z=ps.parse_args()
    fit(z.tau,z.L,z.a,z.b,z.csv)
