"""Replay S5's 130..131 configuration with finite positive and square-weight bounds."""
from bisect import bisect_right
from functools import lru_cache
from pathlib import Path
import json
import math
import sys
import numpy as np
from flint import arb, ctx

HERE = Path(__file__).resolve().parent
S5 = HERE.parent/'S5_greaves_end_to_end'
sys.path.insert(0,str(S5))
from main_s5 import (Q, ball, gram, mesh, prime_integral, rosser_factor, lower,
                     s5_weight, weight_params)
from engine_s5 import direct_square
from pair_s5 import pair_cell
from positive_bplus import positive_select
from positive_buchstab import base_buchstab
from finite_bounds import sieve, numerator_cap
from finite_rosser import finite_factor

ctx.prec = 144
STEPS = 128
MAXR = 1 << 22
M = 2_000_000


def last(log_end):
    """Largest integer strictly below exp(log_end); assert the outward enclosure resolves it."""
    return int(log_end.exp().ceil().unique_fmpz()) - 1


@lru_cache(maxsize=1)
def gram_prefix():
    inds = np.arange(MAXR + 1, dtype=np.int64)
    phi = inds.copy()
    residual = inds.copy()
    sigma = np.ones_like(inds)
    sf = np.ones(MAXR + 1, dtype=bool)
    for p in range(2, 2049):
        if residual[p] != p:
            continue
        multiples = slice(p,None,p)
        phi[multiples] -= phi[multiples] // p
        sigma[multiples] *= p+1
        residual[multiples] //= p
        sf[p*p::p*p] = False
    sf[0] = False
    residual[~sf] = 1
    phi[~sf] = 1
    rest = residual > 1
    phi[rest] -= phi[rest] // residual[rest]
    sigma[rest] *= residual[rest] + 1
    scale = 1 << 30
    # For squarefree k, sigma(k) <= k sum_{j<=k} 1/j < 17*k.
    # Even temporary sieve products for non-squarefree k satisfy prod (p+1) <= sigma(k).
    ng = np.where(sf, (1 << 48) // phi, 0)
    nk = np.where(sf, (scale*sigma+phi-1)//phi, 0)
    # Individual terms and totals stay below int64, by 1/phi<=d(d)/d
    # or the a posteriori prefix-growth check below (no single increment >=2^63).
    g = np.cumsum(ng)
    k = np.cumsum(nk)
    assert (g[1:]>=g[:-1]).all() and (k[1:]>=k[:-1]).all()
    return g,k


class PrimePrefix:
    def __init__(self, cuts):
        primes = np.flatnonzero(np.frombuffer(sieve(M),dtype=np.uint8))
        self.primes = primes
        self.scale = 1 << 54
        self.sum = np.concatenate(([0],np.cumsum(self.scale // primes)))
        assert (self.sum[1:]>=self.sum[:-1]).all()
        value = arb(1)
        i = 0
        self.products = {}
        for cut in sorted(set(cuts)):
            assert cut<=M
            j = bisect_right(primes,cut)
            for p in primes[i:j]:
                value *= arb(int(p)-1)/int(p)
            self.products[cut] = value
            i=j

    def reciprocal_bounds(self,cut):
        assert cut<=M
        i = bisect_right(self.primes, cut)
        s = int(self.sum[i])
        return arb(s)/self.scale, arb(s+i)/self.scale


def new_positive(data,tau,a,b,Tbase,Tpos,old,tag_start=463181):
    U,V,W = weight_params(tau)
    ell = 130*tau
    lengths = [tau*(130+Q(i,STEPS)) for i in range(STEPS+1)]
    zend = [last(ball(b*l)) for l in lengths]
    primes = PrimePrefix(zend)
    inner_factor=finite_factor(primes.primes,zend[-1],tag_start)
    assert all(x[0]=='abs' for x in data['marked'])
    assert Q(data['root']['c'])==b and not data['root']['levels']
    heights=[]
    edges=[a]
    _,_,grid,coarse,_=data['grids']
    for tl,th in zip(mesh(a,b,coarse),mesh(a,b,coarse)[1:]):
        fine=mesh(tl,th,grid)
        edges.extend(fine[1:])
        for u,v in zip(fine,fine[1:]):
            assert (Tpos/tau-v)/b>=2
            factor=inner_factor((Tpos/tau-v)/b).max(0)
            heights.append(ball(s5_weight(u,U,V))*factor)
    ro=inner_factor(Tbase/(tau*b))
    assert ro>0
    base_old=ball(W)*lower(b,Tbase/tau,ell)
    exact_point=None
    out=None
    product_min=None
    # For a given ell, represent sum_i h_i (H_{i+1}-H_i) by its signed endpoints.
    coeffs=[-heights[0]]+[left-right for left,right in zip(heights,heights[1:])]+[heights[-1]]
    def mass_bounds(l):
        return [primes.reciprocal_bounds(last(ball(e*l))) for e in edges]
    s0=mass_bounds(lengths[0])
    for j,(lo,hi) in enumerate(zip(lengths,lengths[1:])):
        s1=mass_bounds(hi)
        total=arb(0)
        for h,(vl,vh),(wl,wh) in zip(coeffs,s0,s1):
            # h*H at this endpoint, for all ell in the interval.
            total+=(h*vl).min(h*wh)
        prod=ball(lo)*primes.products[zend[j+1]]
        bracket=ball(W)*ro+total
        assert prod>0 and bracket>0
        value=prod*bracket
        out=value if out is None else out.min(value)
        product_min=prod if product_min is None else product_min.min(prod)
        if j==0:
            f=ball(lo)*primes.products[zend[0]]
            exact_point=f*(ball(W)*ro+sum((h*vl).min(h*vh) for h,(vl,vh) in zip(coeffs,s0)))
            print('ell V at L=130',f.str(15),'S5 lower',
                  ((-arb.const_euler()).exp()/ball(b)*(1-1/(2*ball(ell*b)**2))).str(15))
        s0=s1
    z=last(ball(a*ell))
    print('z,Zb L=130',ball(a*ell).exp().str(13),ball(b*ell).exp().str(13),
          'counts p< ends',bisect_right(primes.primes,z),bisect_right(primes.primes,zend[0]))
    at10000=bisect_right(primes.primes,9999)
    v=arb(1)
    for p in primes.primes[:at10000]:
        v *= arb(int(p)-1)/int(p)
    print('p<1e4 product',v.str(17),'count',at10000,'S5 exact tag cutoff',463181)
    primorial=math.prod(map(int,primes.primes[:at10000]))
    print('wheel log10(period)',(arb(primorial).log()/arb(10).log()).str(12),
          'log10(2^1229/h) at L=130',
          ((at10000*arb(2).log()-arb(2).log()-65)/arb(10).log()).str(12))
    print('ell V lower full slab',product_min.str(15),'positive old/new/new at point',
          (base_old+old['positive']).str(15) if tag_start==463181 else 'n/a',out.str(15),exact_point.str(15))
    # Finite bad-square calculation with all previously used weights left unchanged.
    L1=tau*131
    square = ball(W*L1)/M
    for p0 in primes.primes[bisect_right(primes.primes,z):]:
        p=int(p0)
        lp=arb(p).log()
        w=(9*ball(U-Q(1,3))*lp**2/ball(ell)).min(ball(W*L1))
        square+=w/(p*p)
    square+=ball(W*L1)*(1+(-arb(130)/2).exp())*(-arb(130)/6).exp()
    print('square old/new',old['square'].str(15),square.str(15))
    return out, square


def verify(signed=False,data=None,T=Q(2087,4000),details=None):
    data=json.loads((S5/'repair130.json').read_text(encoding='utf8')) if data is None else data
    tau,a,b,Tbase,Tpos,H=map(Q,data['exponents'])
    U,V,W=weight_params(tau)
    ell=130*tau
    top=131*tau
    pg,fg,mg,coarse,_=data['grids']
    old=positive_select(tau,130,a,b,mg,Tbase,Tpos,coarse,witness=data['marked'])
    root_cost=arb(0)
    if (last(ball(b*top))<=M and all(x[0]=='abs' for x in data['marked'])
            and Q(data['root']['c'])==b and not data['root']['levels']):
        newpos,badsquare=new_positive(data,tau,a,b,Tbase,Tpos,old)
    else:
        root,root_cost,_=base_buchstab(tau,130,b,Tbase,min(Q('.15'),b),
                                      data['grids'][-1],witness=data['root'])
        newpos=root+old['positive']
        badsquare=old['square']
    grant=newpos-badsquare-old['rem_base']-old['rem_positive']-root_cost
    G,A=gram_prefix()
    cols=[[] for _ in range(6)]
    edges=[b]
    eligible=0
    cut=0
    if isinstance(T,(list,tuple)):
        assert len(T)==len(data['rows'])
    for i,r0 in enumerate(data['rows']):
        take=Q(T[i]) if isinstance(T,(list,tuple)) else Q(T)
        t,t1=edges[-1],Q(r0[0])
        assert b<=t<t1<=U and take>tau*t1
        r=(take/tau-t1)/2
        c=min(t,r,(1-t1)/2)
        assert 0<c<=r<=2*c and c<=t and 2*c+t1<=1
        g,d=gram(r,c,ell)
        gnorm=g+d/ball(top)
        old_main=1/gnorm
        exp_max=ball((take-Q(1,2))*(131 if take>=Q(1,2) else 130)).exp()
        old_abs=direct_square(r,ell,g,d,0,130)*exp_max
        denom=gnorm
        cap=numerator_cap(ball(r*ell))
        cap2=cap**2
        if r==c and last(ball(r*top))<=MAXR:
            eligible+=1
            gm=kn=None
            for j in range(STEPS):
                lo=tau*(130+Q(j,STEPS))
                hi=lo+tau/STEPS
                small,big=last(ball(r*lo)),last(ball(r*hi))
                gi=arb(int(G[small]))/(1<<48)/ball(hi)
                ki=arb(int(A[big]))/(1<<30)/ball(r*lo).exp()
                gm=gi if gm is None else gm.min(gi)
                kn=ki if kn is None else kn.max(ki)
            denom=denom.max(gm)
            cap2=cap2.min(kn**2)
        else:
            cut+=int(r!=c)
        new_main=1/denom
        fa=exp_max/(ball(2*ell)*denom**2)
        new_abs=old_abs.min(cap2*fa)
        if signed:
            from joint_signed import signed_cap
            new_abs=new_abs.min(signed_cap(ball(r*ell))*fa)
        m,e=pair_cell(t,t1,r,c,ell,tau,H,a,pg,g,d,lambda s:s5_weight(s,U,V),W,131)
        sub=mesh(t,t1,fg)
        for u,v in zip(sub,sub[1:]):
            w=ball(W-s5_weight(u,U,V))
            mass=w*(-ball((t1-v)*ell)).exp()
            for col,h in zip(cols,(w*old_main,w*new_main,m,e,old_abs*mass,new_abs*mass)):
                col.append(h)
        edges.extend(sub[1:])
    assert edges[0]==b and edges[-1]==U and all(i<j for i,j in zip(edges,edges[1:]))
    if details is not None:
        details.update(grant=grant,edges=edges,
                       fixed=[j+m+e for j,m,e in zip(cols[1],cols[2],cols[3])],
                       fee=cols[-1])
    om,nm,pm,pe,oa,na=(prime_integral(edges,col,ell,True)[0] for col in cols)
    room=grant-nm-pm-pe
    print('rows',len(data['rows']),'full finite gram/numerator rows',eligible,'restricted rows',cut)
    print('normalized grant, original/revised joint main, pair main, pair fee',
          *(x.str(15) for x in (grant,om,nm,pm,pe)))
    print('old/new joint charge',oa.str(15),na.str(15),'room',room.str(15),
          'charge/room',(na/room).str(15),'ledger',(room-na).str(15))
    return room,na


if __name__=='__main__':
    verify('--signed' in sys.argv)
