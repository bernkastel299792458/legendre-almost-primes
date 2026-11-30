"""Finite-slab LCM second moments via the two original square-weighted axes."""
from functools import lru_cache
from fractions import Fraction as Q
from math import gcd, prod, comb, factorial

from flint import arb, ctx, fmpz
from joint_signed import PRIMES, ball
from joint_envelope import denominators


@lru_cache(maxsize=8)
def harmonic_constant(prec):
    P=210
    density=ball(Q(48,P))
    h=arb(0)
    largest=arb(0)
    discrepancy=Q(0)
    count=0
    for k in range(1,P+1):
        if gcd(k,P)==1:
            count+=1
            h+=1/arb(k)
        largest=largest.max(h-density*arb(k).log())
        discrepancy=max(discrepancy,abs(count-Q(48*k,P)))
    # For real Y the counting error can change by a further density between integers.
    return largest.max(h-density*arb(P).log()+2*(ball(discrepancy)+density)/P)


@lru_cache(maxsize=12)
def local_bounds(alpha,prec):
    """For one original axis, square-weighted prefix constants before log R and G."""
    P=210
    al=ball(alpha)
    z={p:2+arb(p)**(-al) for p in PRIMES}
    types=[-1 if any(k%(p*p)==0 for p in PRIMES) else
           sum((1<<i) for i,p in enumerate(PRIMES) if k%p==0) for k in range(1,P*P+1)]
    # v(p)=(2+p^-alpha)H(p)^2-2 <= p^-alpha +9/(p-1), using p>=2.
    N=997
    V=(arb(N)**(-al)/al+arb(9)/N).exp()
    for p in range(11,N+1):
        if fmpz(p).is_prime():
            v=(2+arb(p)**(-al))*ball(Q(p,p-1))**2-2
            V*=1+v/p
    J=denominators(prec)
    localh=[prod(z[p] for i,p in enumerate(PRIMES) if mask & (1<<i)) for mask in range(16)]
    localw=[prod(ball(Q(p,p-1))**2 for i,p in enumerate(PRIMES) if mask & (1<<i)) for mask in range(16)]
    scale=1<<44
    table=[]
    for j in range(13):
        # The 13th entry drops the two Selberg weights using |lambda|<=1.
        vals=[int((arb(scale)*localh[mask]*(localw[mask]*J[mask][j]**2 if j<12 else 1)).upper().ceil().unique_fmpz())
              for mask in range(16)]
        vals.append(0)
        aa,bb,total=0,1,0
        for n,t in enumerate(types,1):
            total+=vals[t]
            if total*bb>aa*n:
                aa,bb=total,n
        table.append(V*ball(Q(aa,bb*scale)))
    return table


@lru_cache(maxsize=24000)
def bounds(r,c,left,right,prec):
    import main_s5 as main
    g,d=main.gram(r,c,left)
    G=g*ball(left)+d
    assert G>0
    radius=ball(r*right)
    harm=harmonic_constant(prec)+ball(Q(48,210))*radius
    # N=R^2/2^j is the dyadic upper endpoint. The output M_j satisfies
    # sum_{N/2<m<=N} |A_m|^2 <= N M_j^2.
    choices=[]
    for alpha in (Q(1,2),Q(1),Q(1,4)):
        table=local_bounds(alpha,prec)
        norm=arb(0)
        tail=table[-1]
        row=[]
        rank=arb(2)**ball(alpha/2)
        step=arb(2)**ball((1+alpha)/2)
        for j in range(48):
            b=tail.min(table[j]/G**2) if j<12 else tail
            norm+=b/(1<<j)
            row.append(rank*harm*norm)
            rank*=step
        choices.append(row)
    return [a.min(b).min(c) for a,b,c in zip(*choices)]


@lru_cache(maxsize=1)
def exact_prefix_moments():
    limit=1<<18
    vals=[1]*(limit+1)
    composite=bytearray(limit+1)
    for p in range(2,limit+1):
        if composite[p]:
            continue
        for k in range(p,limit+1,p):
            composite[k]=1
            vals[k]*=9
        for k in range(p*p,limit+1,p*p):
            vals[k]=0
    aa,bb,total=0,1,0
    caps=[]
    for k in range(1,limit+1):
        total+=vals[k]
        if total*bb>aa*k:
            aa,bb=total,k
        if k&(k-1)==0:
            caps.append(Q(aa,bb))
    return caps


@lru_cache(maxsize=24)
def local_multipliers(alpha,prec):
    P=210
    al=ball(alpha)
    # h=9 for alpha=0 is the plain representation count, with no gcd penalty.
    vals=[prod((2+arb(p)**(-al))**2 for i,p in enumerate(PRIMES) if s&(1<<i)) for s in range(16)]
    scale=1<<44
    vals=[int((arb(scale)*x).upper().ceil().unique_fmpz()) for x in vals]
    aa,bb,total=0,1,0
    for n in range(1,P*P+1):
        if any(n%(p*p)==0 for p in PRIMES):
            continue
        s=sum(1<<i for i,p in enumerate(PRIMES) if n%p==0)
        total+=vals[s]
        if total*bb>aa*n:
            aa,bb=total,n
    h=ball(Q(aa,bb*scale))
    if alpha:
        N=997
        # Integer tail begins after N, so integral y^(-1-alpha) starts at N.
        h*=(4*arb(N)**(-al)/al+arb(N)**(-2*al)/(2*al)).exp()
        for p in range(11,N+1):
            if fmpz(p).is_prime():
                v=arb(p)**(-al)
                h*=1+(4*v+v*v)/p
    return h


ALPHAS=(Q(0),Q(1,8),Q(1,4),Q(1,2),Q(1))


@lru_cache(maxsize=5000)
def local_log_caps(y,prec):
    assert y>=0
    c=harmonic_constant(prec)
    dy=ball(Q(48*y,210))
    vals=[]
    for alpha in ALPHAS:
        power=3 if alpha else 8
        poly=sum(comb(power,k)*c**(power-k)*dy**k/factorial(k) for k in range(power+1))
        vals.append((poly*local_multipliers(alpha,prec)).sqrt())
    return vals


def finite_tail(r,left,right,weights,current,tail,prec):
    """Return finite M_j from current effective first moments and their old tail.

    The return is ready for series(p, row, arb(0)). current[j] already
    includes the two Selberg weights; tail is the fully grown S5 old tail.
    """
    y=ball(2*r*right)
    ln2=arb(2).log()
    last=int((y/ln2).upper().floor().unique_fmpz())
    ranks=[arb(2)**ball(a) for a in ALPHAS]
    steps=ranks[:]
    table=[]
    exact=exact_prefix_moments()
    for j in range(last+1):
        up=y-j*ln2
        ceiling=max(0,int(up.upper().ceil().unique_fmpz()))
        values=local_log_caps(ceiling,prec)
        local=values[0]
        for step,rank,v in zip(steps[1:],ranks[1:],values[1:]):
            local=local.min(rank*v)
        ranks=[v*b for v,b in zip(ranks,steps)]
        # If N<=2^k, the running maximum of the prefix divided by its
        # integer argument up to 2^k bounds every possible real N>=1.
        k=max(0,int((up/ln2).upper().ceil().unique_fmpz()))
        if k<len(exact):
            local=local.min(ball(exact[k]).sqrt())
        if j<len(weights):
            local*=weights[j]**2
        old=current[j] if j<len(current) else tail
        table.append(old.min(local))
    return table
