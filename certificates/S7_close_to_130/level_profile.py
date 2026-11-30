"""Floating parameter discovery for the finite signed, directly counted Selberg family.

The score is the joint-fee divisor needed to close the ledger. The selected
130 parameters are subsequently replayed with interval arithmetic.
"""
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import csv
import json
import math
import sys
import numpy as np

HERE = Path(__file__).resolve().parent
S5 = HERE.parent/'S5_greaves_end_to_end'
sys.path.insert(0, str(S5))
import main_s5 as s5
import joint_signed


@lru_cache(maxsize=1)
def envelopes():
    s5.ctx.prec = 144
    sums, tails = s5.s5_envelope(s5.ctx.prec)
    return np.array(sums[0], dtype=float)/float(s5.S5_SCALE), float(tails[0])


def lower(s):
    charges, tail = envelopes()
    s = np.asarray(s)
    h = np.where(s<=3, np.exp(-s), 3*np.exp(-s)/s)
    return np.maximum(0, 1-charges[np.clip((s*2048).astype(int),0,16*2048)]-tail*h)


@lru_cache(maxsize=1)
def signed_table():
    # Upward rounding of log R to a grid is not used in a certificate.
    lr = np.linspace(0,40,401)
    cap = np.array([float(joint_signed.signed_cap(s5.arb(v))) for v in lr])
    return lr, cap


@lru_cache(maxsize=1)
def small_gram():
    maxn = 1<<17
    phi = np.arange(maxn+1,dtype=np.int64)
    free = np.ones(maxn+1,dtype=bool)
    free[0] = False
    phi[0] = 1
    for p in range(2,maxn+1):
        if phi[p]==p:
            phi[p::p] -= phi[p::p]//p
            free[p*p::p*p] = False
    return np.cumsum(free/phi)


def gram(r,c,ell):
    r = np.maximum(r,1e-9)
    c = np.maximum(c,1e-9)
    v = r*ell
    k = np.minimum(len(small_gram())-1, np.exp(np.minimum(v,12)).astype(int))
    den = np.where(v<11.7, small_gram()[k], v+1.332-12*np.exp(-v/3))
    den = np.maximum(den,v+np.where(v>2,1.14,0))
    excess = np.log(np.maximum(1,r/c))
    den -= (1+1/np.expm1(np.maximum(c*ell,.01)))*(
        ell*(r*excess-np.maximum(0,r-c))+1.48*excess)
    return np.maximum(.1,den)


def candidates(L,tau,b,alist,ngrid=160,mixed=False):
    ell = L*tau
    U = (2/tau-1)/3
    V = (1-U)/2
    W = U-V
    def w(t):
        return np.minimum(np.minimum(t-V,9*(U-1/3)*t*t),W)
    levels = np.arange(450,557,2)/1000
    # Freeze each q radius at the right endpoint, as in an actual sieve.
    outer = np.r_[b, np.arange(math.floor(b*ngrid)+1, math.ceil(U*ngrid))/ngrid, U]
    tlo,thi = outer[:-1,None],outer[1:,None]
    tmid = (tlo+thi)/2
    r = (levels[None,:]/tau-thi)/2
    c = np.minimum(np.minimum(tlo,r),(1-thi)/2)
    valid = (r>0)&(r<=2*c+1e-14)&((r==c)|(c*ell>=7))
    g = gram(r,c,ell)
    m = (W-w(tmid))*ell/g*np.log(thi/tlo)
    sr = gram(r,c,ell)
    cap = np.interp(np.maximum(0,r*ell), *signed_table())
    cap = np.minimum(cap,np.minimum(3.335677,1.60+38.16*np.exp(-r*ell/2))**2)
    E = (W-w(tmid))*cap*ell/(2*sr**2)*np.exp((levels-.5)*L)*np.log(thi/tlo)
    width=ell*(thi-tlo)
    E *= -np.expm1(-width)/width
    H = .5-2.2/L
    bp = np.arange(0,1/3+.003,.003)
    p = (bp[1:]+bp[:-1])/2
    cut = (p>V)&(p<np.max(c))
    p = p[cut][None,None,:]
    pr=(H/tau-thi[:,:,None]-p)/2
    inner=gram(pr,np.minimum(tlo[:,:,None],pr),ell)
    # Remaining small p whose penalty is not yet paid by the joint square.
    gu=gram(r[:,:,None],c[:,:,None],ell)
    remr = r[:,:,None]-p
    excess=np.log(np.maximum(1,np.maximum(0,remr)/np.maximum(c[:,:,None],1e-9)))
    top = np.maximum(0,remr)*ell+1.48-ell*(remr*excess-np.maximum(0,remr-c[:,:,None]))
    lam = np.maximum(0,1-(1+1/np.expm1(np.maximum(.1,ell*p)))*top/gu)
    unpaid = np.maximum(0,w(p)-(W-w(thi[:,:,None]))*lam**2)
    active = (p<c[:,:,None])&(unpaid>0)
    pm = np.where(active,np.where(pr>0,unpaid*(ell/inner+
             np.minimum(3.335677,1.6+38.16*np.exp(-pr*ell/2))**2*ell/(2*inner**2)*np.exp((H-.5)*L)),1e5),0)
    pm *= .003/p*np.log(thi/tlo)[:,:,None]
    penalty = np.where(valid,0,1e6)
    if mixed:
        from mixed_profile import oscillation
        osc=oscillation(L,tau,outer,levels,r,c,g,W,w,H)
    root_gaps=np.arange(2.5,12.01,.25)
    Troot=.5-root_gaps/L
    rootm = W*np.exp(-np.euler_gamma)/b*lower(Troot/(b*tau))*(1-1/(2*(b*ell)**2))
    rootcost=W*ell/2*.0432*np.exp(-root_gaps)
    rootix=(rootm-rootcost).argmax()
    results = []
    for a in alist:
        if not V<a<b or a*ell<7:
            continue
        u=np.linspace(a,b,130)
        mid=(u[1:]+u[:-1])/2
        weights=w(mid)*np.log(u[1:]/u[:-1])
        mp=(lower((Troot[:,None]/tau-mid[None,:])/b)@weights)*np.exp(-np.euler_gamma)/b*(1-1/(2*(b*ell)**2))
        pcost=sum(weights)*ell/2*.0432*np.exp(-root_gaps)
        ix=(mp-pcost).argmax()
        square=min(W*ell,9*(U-1/3)*(a*a*ell+2*a+2/ell))/np.expm1(a*ell)+W*ell*math.exp(-L/6)
        grant=rootm[rootix]-rootcost[rootix]+mp[ix]-pcost[ix]-square
        cost=m+np.sum(pm*(p>=a),axis=2)+penalty
        if mixed:
            from mixed_profile import choose_mixed
            choice=choose_mixed(L,tau,a,b,outer,levels,cost,E,osc,grant,W,w)
            results.append((*choice,a,b,root_gaps[rootix],root_gaps[ix],outer))
            continue
        def choose(factor):
            idx=(cost+E/factor).argmin(axis=1)
            ids=np.arange(len(idx))
            return grant-cost[ids,idx].sum(), E[ids,idx].sum(), idx
        lo,hi=.001,1e5
        for _ in range(24):
            test=math.sqrt(lo*hi)
            room,charge,idx=choose(test)
            if room*test>charge:
                hi=test
            else:
                lo=test
        room,charge,idx=choose(hi)
        net,actual,idx1=choose(1)
        results.append((hi,room,charge,float(net-actual),a,b,root_gaps[rootix],root_gaps[ix],outer,levels[idx]))
    return results


def run():
    s5.ctx.prec=144
    by_l=[]
    allrows=[]
    for L in (130,140,150,165,180,200,230,260,300,350,400,435,468):
        winners=[]
        for tau in (.512,.515,.52,.525,.53,.535,.54,.545,.55,.555,.56,.565,.57):
            alist = sorted(set([i/100 for i in range(6,16)]+[math.ceil(7000/(L*tau))/1000]))
            bmin=math.ceil(1000*13.047/(L*tau))/1000
            choices = []
            for b in sorted(set([i/100 for i in range(15,26)]+[bmin])) :
                if b*L*tau<=math.log(s5.S5_END) or 3*b*tau>.5-12/L:
                    continue
                choices+=candidates(L,tau,b,alist)
            if choices:
                best=min(choices,key=lambda row:row[0])
                winners.append((best,tau))
                allrows.append([L,tau,*best[:8]])
        best,tau=min(winners,key=lambda v:v[0][0])
        by_l.append([L,tau,*best[:8]])
        print(L,tau,*[round(v,8) for v in best[:8]],flush=True)
        if L==130:
            _,_,_,_,a,b,rg,pg,outer,levels=best
            tq,aq,bq=map(lambda x:Q(str(x)),(tau,a,b))
            root,mark=(Q(1,2)-Q(str(v))/L for v in (rg,pg))
            u=s5.weight_params(tq)[0]
            ends=s5.mesh(bq,u,160)[1:]
            assert len(ends)==len(levels)
            data={'exponents':list(map(str,(tq,aq,bq,root,mark,Q(1,2)-Q('2.2')/L))),
                  'grids':[360,3200,1600,120,1600], 'root':{'c':str(bq),'levels':[]},
                  'marked':[['abs',str(mark),None]]*(len(s5.mesh(aq,bq,120))-1),
                  'rows':[[str(t),'abs',str(Q(round(float(T)*1000),1000))] for t,T in zip(ends,levels)]}
            (HERE/'profile130.json').write_text(json.dumps(data,separators=(',',':')),encoding='utf8')
    fields=['L','tau','factor','room','joint_fee','best_net_at_face_value','a','b','root_gap_times_L','marked_gap_times_L']
    for name,rows in [('profile_best.csv',by_l),('profile_all.csv',allrows)]:
        with (HERE/name).open('w',newline='',encoding='utf8') as out:
            w=csv.writer(out)
            w.writerow(fields)
            w.writerows(rows)

if __name__ == '__main__':
    run()
