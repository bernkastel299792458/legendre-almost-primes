"""Weighted second moments for the two axes of the finite-slab g,e branch."""
from fractions import Fraction as Q
from functools import lru_cache
from math import prod

from flint import arb, ctx, fmpz
from joint_signed import ball, PRIMES
from joint_envelope import denominators

MOD=210**2
SPACE=range(1<<len(PRIMES))


@lru_cache(maxsize=2)
def periodic_norms(prec):
    # For p>7, expand (n/phi(n))^2 using nonnegative divisor weights.
    # For p>N its logarithmic tail is <= 3 sum_{m>N} 1/(m(m-1)).
    N=997
    large=(arb(3)/N).exp()
    for p in range(11,N+1):
        if fmpz(p).is_prime():
            large*=1+(ball(Q(p,p-1))**2-1)/p
    scales=[ball(prod(Q(p,p-1) for i,p in enumerate(PRIMES) if s & (1<<i))) for s in SPACE]
    types=[]
    for n in range(1,MOD+1):
        types.append(-1 if any(n%(p*p)==0 for p in PRIMES) else
                     sum(1<<i for i,p in enumerate(PRIMES) if n%p==0))
    J=denominators(prec)
    scale=1<<44
    res=[]
    for s in SPACE:
        row=[]
        for j in range(12):
            vals=[0 if s & t else int(((scales[t]*J[s|t][j])**2*scale).upper().ceil().unique_fmpz()) for t in SPACE]
            vals.append(0) # type=-1 is a multiple of a forbidden prime square
            aa,bb,acc=0,1,0
            for n,t in enumerate(types,1):
                acc+=vals[t]
                if acc*bb>aa*n:
                    aa,bb=acc,n
            row.append(scales[s]*(large*ball(Q(aa,scale*bb))).sqrt())
        res.append(row)
    return res


@lru_cache(maxsize=100)
def probabilities(A,B,prec):
    A,B=Q(A),Q(B)
    pp=[arb(p)**ball(-A)+arb(p)**ball(-B) for p in PRIMES]
    probs=[prod((z if s&(1<<i) else arb(1))/(1+z) for i,z in enumerate(pp)) for s in SPACE]
    ratios=[]
    N=97
    for d,mult in ((1,1),(2,3)):
        tail=(1+1/arb(N))*mult*(arb(N)**ball(-A)/ball(A)+arb(N)**ball(-B)/ball(B))
        gain=tail.exp()
        for p in range(11,N+1):
            if fmpz(p).is_prime():
                z=arb(p)**ball(-A)+arb(p)**ball(-B)
                gain*=(1+z*ball(Q(p,p-1))**d)/(1+z)
        ratios.append(gain)
    return probs,*ratios


def series(p, weights):
    u=arb(2)**ball(-p)
    v=1/(1-u)
    for w in reversed(weights):
        v=w+u*v
    return u*v


def geometry(p,q,phase,weights,den,prec):
    """Upper bound replacing B_p B_q H in the S5 (g,e) nonzero-frequency term."""
    import ledger_s5 as ledger
    A,B=p+q+phase,p+q+2*phase
    H=ledger._j_smooth_gcd(A,B,prec)
    probs,gain1,gain2=probabilities(A,B,prec)
    oldp,oldq=series(p,weights),series(q,weights)
    resonant=ball(Q(15,8)).sqrt() if phase>0 else arb(1)
    acc=arb(0)
    for s,row in enumerate(periodic_norms(prec)):
        bounds=[w.min(n/den) for w,n in zip(weights,row)]
        newp,newq=series(p,bounds),series(q,bounds)
        partial=(oldp*oldq).min(gain1*newp*oldq).min(resonant*gain1*oldp*newq).min(resonant*gain2*newp*newq)
        acc+=probs[s]*partial
    return H*acc
