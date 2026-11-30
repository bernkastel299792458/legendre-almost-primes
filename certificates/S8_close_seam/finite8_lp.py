"""Finite Type-I upper weights for B consecutive quotient integers.

The optimizer proposes weights and multipliers. The reported primal and dual
endpoints are obtained with integers. Run with -B when importing S7.
"""
import argparse
from fractions import Fraction as Q
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import sys

import numpy as np
from flint import arb, ctx, fmpq
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack

ctx.prec = 100
PRIMES = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79]
SCALE = 10**8
BOUND = 2


@cache
def wheel(w):
    ok = np.ones(w, dtype=np.int8)
    for p in PRIMES:
        if w % p == 0:
            ok[::p] = 0
    assert prod(p for p in PRIMES if w % p == 0) == w and 2*w < 2**31
    return np.concatenate((np.zeros(1,dtype=np.int32), np.cumsum(np.tile(ok, 2), dtype=np.int32)))


@cache
def wheel_range(w, k):
    a = wheel(w)
    t,r = divmod(k,w)
    counts = a[r:r+w]-a[:w]
    whole=t*int(a[w])
    return int(counts.min())+whole, int(counts.max())+whole


def ball(q):
    q = Q(q)
    return arb(fmpq(q.numerator, q.denominator))


def lp(block, w, count, denom_limit, freeze=False):
    ps = [p for p in PRIMES if w % p][:count]
    assert len(ps) == count
    divisors = [1]
    for p in ps:
        divisors += [p*k for k in divisors]
    masks = [i for i,d in enumerate(divisors) if d<=denom_limit]
    ds = [divisors[m] for m in masks]
    lower = np.array([wheel_range(w,block//d)[0] for d in ds],dtype=np.int64)
    upper = np.array([wheel_range(w,-(-block//d))[1] for d in ds],dtype=np.int64)
    assert min(lower)>=0 and np.all(lower<=upper)
    cases = np.arange(2**count)
    inc = csr_matrix(np.array([(cases&m)==m for m in masks], dtype=np.int64).T)
    rhs = np.zeros(len(cases),dtype=np.int64)
    rhs[0] = 1
    n = len(ds)
    opt = linprog(np.r_[upper,-lower], A_ub=hstack([-inc,inc]).tocsr(), b_ub=-rhs,
                  bounds=(0,BOUND), method='highs')
    assert opt.success, opt.message
    coeff = np.rint((opt.x[:n]-opt.x[n:])*SCALE).astype(np.int64)
    assert 2*BOUND*SCALE*n < 2**62
    repair = max(0,int((rhs*SCALE-inc@coeff).max()))
    coeff[0] += repair
    assert max(abs(coeff))<=BOUND*SCALE and np.all(inc@coeff>=rhs*SCALE)
    density = Q(int(wheel(w)[w]), w)
    weights = [(d,Q(int(a),SCALE)) for d,a in zip(ds,coeff) if a]
    main = block*density*sum(a/d for d,a in weights)
    # Use Python integers for the objective even in substantially longer blocks.
    lkup = {d:(int(lo),int(hi)) for d,lo,hi in zip(ds,lower,upper)}
    up = sum(a*lkup[d][a>0] for d,a in weights)
    y = np.maximum(0,np.rint(-opt.ineqlin.marginals*SCALE)).astype(np.int64)
    assert sum(map(int,y))<2**62 and block*SCALE<2**62
    ycol = inc.T@y
    penalty = sum(max(0,int(t)-int(h)*SCALE,int(l)*SCALE-int(t))
                  for t,h,l in zip(ycol,upper,lower))
    low = Q(int(y[0])-BOUND*penalty,SCALE)
    assert 0<=up-low<Q(1,1000) and main<=up
    if freeze:
        factor = gcd(SCALE, gcd(*(int(v) for v in coeff)))
        return [block,int(up),SCALE//factor,
                [[mask,int(a)//factor] for mask,a in zip(masks,coeff) if a]]
    # A reference Selberg square on the same primes. Use its actual merged
    # coefficients, their signs, and the same one-sided costs.
    selberg = None
    for rad in sorted({1,isqrt(denom_limit)} | {d for d in ds if d*d<=denom_limit}):
        eligible = [(m,d) for m,d in zip(masks,ds) if d<=rad]
        gram = {m:Q(1,prod(p-1 for i,p in enumerate(ps) if (m>>i)&1))
                for m,d in eligible}
        norm = sum(gram.values())
        lam = [(m,(-1)**m.bit_count()*d*sum(g for j,g in gram.items() if j&m==m)/norm)
               for m,d in eligible]
        beta = {}
        for m,a in lam:
            for k,b in lam:
                d=divisors[m|k]
                beta[d]=beta.get(d,0)+a*b
        main_s = block*density/norm
        up_s = sum(a*lkup[d][a>0] for d,a in beta.items())
        if selberg is None or up_s<selberg[0]:
            selberg = up_s, main_s, rad
    return low,up,main,selberg,n,len(weights),int(up),density


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--wheel',type=int,default=510510)
    p.add_argument('--primes',type=int,default=10)
    p.add_argument('--reference',action='store_true')
    p.add_argument('--blocks',type=int,nargs='*')
    args=p.parse_args()
    if args.reference:
        sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'S7_close_to_130'))
        from extension_wheel import upper as s7_upper, MAX_K
    tau,a,t=Q(515,1000),Q(105,1000),Q(88,100)
    def block_at(L):
        return int((2*ball((Q(1,2)-tau*t)*L).exp()).ceil().unique_fmpz())
    samples=[(L,block_at(L)) for L in (130,150,200)] if not args.blocks else [(0,B) for B in args.blocks]
    for L,B in samples:
        low,up,main_s,sel,n,supp,imax,density=lp(B,args.wheel,args.primes,B)
        print('L,B,W,other primes,columns,active',L,B,args.wheel,args.primes,n,supp,
              'LP lower/upper',low,up,'integer cap',imax,flush=True)
        print(' densities on B integers: Selberg main,fee,total,R',
              *(float(v/B) for v in (sel[1],sel[0]-sel[1],sel[0])), sel[2],
              'LP main,fee,total',*(float(v/B) for v in (main_s,up-main_s,up)),flush=True)
        if args.reference and L:
            # Every H in (B-1,B] has at most B consecutive integers.
            # Both methods are uniform on this range; print S7 at its lower end.
            from extension_wheel import candidates, short_density, smooth_limit
            smooth=smooth_limit(ball(a*tau*L),MAX_K)
            hull,_=candidates(smooth,MAX_K)
            old=min(m+e/Q(B-1) for m,e,*_ in hull)
            if B-1<5000:
                old=min(old,short_density(Q(B-1)))
            print(' density on B-1<H<=B: S7 finite wheel, new',float(old),float(Q(imax,B-1)),flush=True)


if __name__=='__main__':
    main()
