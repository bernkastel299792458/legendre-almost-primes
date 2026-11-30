"""Propose a monotone certified Greaves shape from the fixed-row positive-part costs."""
from tune_s8_replay import *
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from math import log
from bisect import bisect_right
import numpy as np
import phase8_kernel as ph

def solve(data,L,a,nodes=32):
    stop=L+1
    tau,olda,b,_,_,H=map(Q,data['exponents'])
    U,V,W=s.weight_params(tau)
    ell=tau*L
    z=s.mesh(a,b,nodes) if nodes>500 else [a+(b-a)*i/nodes for i in range(nodes+1)]
    def spars(x):
        if x==b:return [(len(z)-1,1.)]
        i=bisect_right(z,x)-1
        f=float((x-z[i])/(z[i+1]-z[i]))
        return [(i,1-f),(i+1,f)]
    pos=np.zeros(len(z))
    rows=[]; costs=[]; inter=[]
    def addpos(x,k):
        if a<=x<=b:
            for i,f in spars(x): pos[i]+=f*k
    original=s.s5_weight
    s.positive_b_bound=lambda t,t1,sigma,length,fourier=None,details=False: (
        (odd_rosser(t,t1,sigma,length,stop,s.ctx.prec)[0],(None,None)) if details else odd_rosser(t,t1,sigma,length,stop,s.ctx.prec)[0])
    ph.install_pair(s)
    fg,cg=data['grids'][2:4]
    tb=tp=HALF-Q(7,L)
    grant=s.positive_select(tau,L,a,b,fg,tb,tp,cg)
    for start,end,kind,lev in grant['marked_choices']:
        t,t1,T=Q(start),Q(end),Q(lev)
        es=s.mesh(t,t1,fg)
        if kind=='B+':
            m=float(s.lower(b,T/tau-t1,ell))
            addpos(t1,-float(ball(tau)*odd_rosser(t*tau,t1*tau,T-t1*tau,L,stop,s.ctx.prec)[0]))
        for u,v in zip(es,es[1:]):
            if kind!='B+':
                m=float(s.lower(b,T/tau-v,ell))-.043*float(ell)/2*np.exp(float((T-HALF)*L))
            addpos(u,log(float(v/u))*m)
    pg=700
    for ts,te,(met,lev,kind) in data['rows']:
        if met=='wheel':continue
        t,t1,T=Q(ts),Q(te),Q(lev)
        m_q=log(float(t1/t))
        wq=float(W-s.s5_weight(t1,U,V))
        if 'Rosser' in met:
            sigma=T/tau-t1
            capmax=min(sigma,max(a,min(t,(1-t1)/2)))
            c=min(Q(kind),capmax) if met=='free-Rosser' else capmax
            if met!='free-Rosser' and c>a and kind[6:]: c=a+Q(kind[6:])*(c-a)
            if not ball(c*ell)>arb(s.S5_END).log():c=capmax
            cutoff=min(c,sigma/3)
        else:
            r=(T/tau-t1)/2; c=min(t,r,(1-t1)/2)
            if '@' in kind:
                lower=min(c,max(a,r/2)); c=lower+Q(kind.split('@')[1])*(c-lower)
            g,d=s.gram(r,c,ell)
            cutoff=c
        if cutoff<=a:continue
        es=s.mesh(a,cutoff,pg)
        for u,v in zip(es,es[1:]):
            if v>b:break
            payer=float(sum(s.pair_factor(t,t1,v,ell,tau,H,arb(1),stop)))
            fee=m_q*log(float(v/u))*payer
            if 'Rosser' in met: addpos(v,-fee)
            else:
                thr=wq*float(s.singleton(u,r,c,ell,g,d))**2
                if thr < float(v-V):
                    if thr==0: addpos(v,-fee);continue
                    rows.append(spars(v));costs.append(fee);inter.append(thr)
    ii=[];jj=[];vv=[]
    for h,row in enumerate(rows):
        for i,wgt in row:
            ii.append(h);jj.append(i);vv.append(wgt)
        ii.append(h);jj.append(h+len(z));vv.append(-1.)
    for i in range(len(z)-1):
        ii.extend([len(rows)+i]*2);jj.extend([i,i+1]);vv.extend([1.,-1.])
    mat=coo_matrix((vv,(ii,jj)),shape=(len(rows)+len(z)-1,len(z)+len(rows))).tocsr()
    bounds=[(0,float(x-V)) for x in z];bounds[-1]=(float(b-V),float(b-V))
    result=linprog(np.r_[-pos,costs],A_ub=mat,b_ub=np.r_[inter,np.zeros(len(z)-1)],bounds=bounds+[(0,None)]*len(rows),method='highs')
    assert result.success,result.message
    ys=[max(0,min(x-V,Q(round(v*10**7),10**7))) for x,v in zip(z,result.x[:len(z)])]
    ys[-1]=b-V
    for i in range(1,len(ys)):ys[i]=max(ys[i],ys[i-1])
    return [[str(x),str(v)] for x,v in zip(z,ys)]
if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser();ap.add_argument('L',type=int);ap.add_argument('a',type=Q);ap.add_argument('--nodes',type=int,default=32)
    ns=ap.parse_args();data=json.loads((S8/'tune_s8_witness_335.json').read_text())
    knots=solve(data,ns.L,ns.a,ns.nodes)
    (S8/f'tune_s8_knots_{ns.L}_{int(ns.a*1000)}.json').write_text(json.dumps(knots),encoding='utf8')
    evaluate(data,ns.L,ns.L+1,ns.a,knots=knots,phase=True)
