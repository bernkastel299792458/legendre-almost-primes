"""Restricted finite Gram lower bound for any Selberg radius and prime cutoff."""
from functools import lru_cache
import numpy as np

from fractions import Fraction as Q

LIMIT=1<<20


@lru_cache(maxsize=1)
def data():
    # The S7 scale-48 positive increments are lower bounds for mu^2/phi.
    from finite_130 import gram_prefix,sieve
    weights=np.diff(gram_prefix()[0][:LIMIT+1],prepend=0)
    largest=np.zeros(LIMIT+1,dtype=np.int32)
    for p in np.flatnonzero(np.frombuffer(sieve(LIMIT),dtype=np.uint8)):
        largest[p::p]=p
    assert weights[0]==0 and weights[1]==1<<48 and np.all(weights>=0)
    return largest,weights


@lru_cache(maxsize=4)
def prefix(maxprime):
    largest,weights=data()
    out=np.cumsum(np.where(largest<=maxprime,weights,0),dtype=np.int64)
    assert np.all(out[1:]>=out[:-1])
    return out


@lru_cache(maxsize=1024)
def cutoff(logy):
    # ball is imported after the S7 and S5 modules have been initialized.
    from main_s5 import ball
    from flint import arb
    if ball(logy)>arb(LIMIT+1).log():
        return LIMIT
    return min(LIMIT,int((ball(logy).exp().lower().ceil()-1).unique_fmpz()))


@lru_cache(maxsize=8192)
def limited(r,c,ell,top):
    """Lower bound for G(exp(r*l),exp(c*l))/l on ell<=l<=top."""
    from main_s5 import ball
    from flint import arb
    assert 0<c<=r and 0<ell<=top
    # Four rational subslabs; truncate the radius, sieve cutoff and coefficient
    # weights downwards. The denominator of the normalized density uses the top.
    out=None
    for i in range(4):
        lo=ell+(top-ell)*i/4
        hi=ell+(top-ell)*(i+1)/4
        idx=cutoff(r*lo)
        k=cutoff(c*lo)
        g=arb(int(prefix(k)[idx]))/(1<<48)/ball(hi)
        out=g if out is None else out.min(g)
    return out


LOG_SCALE=256
MAX_LOG=25
MAX_PRIME=15000


@lru_cache(maxsize=1)
def rounded_primes():
    from finite_130 import sieve
    from flint import arb
    vals=[]
    for p0 in np.flatnonzero(np.frombuffer(sieve(MAX_PRIME),dtype=np.uint8)):
        p=int(p0)
        up=arb(p).log()*LOG_SCALE
        vals.append((p,int(up.floor().unique_fmpz()),int(up.ceil().unique_fmpz())))
    return vals


@lru_cache(maxsize=64)
def log_prefix(cap):
    """Cumulative lower Gram with upward-rounded logs and upper mass with downward logs."""
    n=LOG_SCALE*MAX_LOG
    gram=np.zeros(n+1,dtype=np.int64)
    mass=np.zeros(n+1,dtype=np.int64)
    gram[0]=1<<48
    mass[0]=1<<16
    assert 0<cap<=MAX_PRIME
    for p,s0,s1 in rounded_primes():
        if p>cap:
            break
        assert s1>=s0>0
        gram[s1:]+=gram[:-s1]//(p-1)
        a=mass[:-s0]
        assert int(a.max())<2**59
        term=a+(2*a+p-2)//(p-1)
        assert int(mass.max())+int(term.max())<2**62
        mass[s0:]+=term
    # Each gram bin is bounded by the full Euler product
    # prod_{p<=cap} p/(p-1) <= prod_{2<=j<=cap} j/(j-1) = cap.
    assert MAX_PRIME*(1<<48)<2**62
    assert sum(map(int,mass))<2**62
    return np.cumsum(gram), np.cumsum(mass)


@lru_cache(maxsize=1024)
def p_lower(c,ell):
    from main_s5 import ball
    return min(MAX_PRIME,int((ball(c*ell).exp().lower().ceil()-1).unique_fmpz()))


@lru_cache(maxsize=1024)
def p_upper(c,top):
    from main_s5 import ball
    return int(ball(c*top).exp().upper().floor().unique_fmpz())


@lru_cache(maxsize=30000)
def gram_log(r,c,ell,top):
    """No large-radius enumeration. Always a lower bound, even if prime/radius is capped."""
    from main_s5 import ball
    from flint import arb
    assert 0<c<=r and 0<ell<=top
    out=None
    for i in range(4):
        lo=ell+(top-ell)*i/4
        hi=ell+(top-ell)*(i+1)/4
        cap=p_lower(c,lo)
        idx=min((r*lo*LOG_SCALE).__ceil__()-1,MAX_LOG*LOG_SCALE)
        g=arb(int(log_prefix(cap)[0][idx]))/(1<<48)/ball(hi)
        out=g if out is None else out.min(g)
    return out


@lru_cache(maxsize=30000)
def mass_log(r,c,ell,top):
    """Upper bound sum sigma(k)/phi(k)/R, or +inf outside the verified range."""
    from main_s5 import ball
    from flint import arb
    if c*top>10 or r*top>MAX_LOG:
        return arb.pos_inf()
    out=None
    for i in range(4):
        lo=ell+(top-ell)*i/4
        hi=ell+(top-ell)*(i+1)/4
        cap=p_upper(c,hi)
        if cap>MAX_PRIME:
            return arb.pos_inf()
        idx=(r*hi*LOG_SCALE).__ceil__()-1
        a=arb(int(log_prefix(cap)[1][idx]))/(1<<16)/ball(r*lo).exp()
        out=a if out is None else out.max(a)
    return out


if __name__=='__main__':
    # Independent trial factorization, including the normalization in both bounds.
    from math import isqrt
    from flint import arb
    import smooth_general as model
    for r,c,ell in [(Q(2),Q(1),Q(3)),(Q(5,2),Q(3,5),Q(4)),(Q(8,5),Q(3,5),Q(6))]:
        maxn=cutoff(r*ell)
        maxp=cutoff(c*ell)
        g=Q(0)
        m=Q(0)
        for k in range(1,maxn+1):
            x=k
            phi=sigma=1
            p=2
            while p<=isqrt(x):
                if x%p==0:
                    x//=p
                    if x%p==0 or p>maxp:
                        break
                    phi*=p-1
                    sigma*=p+1
                p+=1
            else:
                if x==1 or x<=maxp:
                    if x>1:
                        phi*=x-1
                        sigma*=x+1
                    g+=Q(1,phi)
                    m+=Q(sigma,phi)
        gl=gram_log(r,c,ell,ell)
        mu=mass_log(r,c,ell,ell)
        assert gl<model.ball(g/ell) and mu>model.ball(m)/model.ball(r*ell).exp()
        print('exact trial check for R <',maxn+1,'p <=',maxp,flush=True)
    for L,t,a in [(160,'.519','.065'),(185,'.521','.059'),(200,'.520','.068'),(220,'.520','.064')]:
        ell=Q(L)*Q(t)
        top=Q(L+1)*Q(t)
        c=Q(a)
        r=Q(5,2)*c
        print(L,'analytic G/ell',model.denominator(r,c,ell,top)[0].str(12),
              'log DP G/ell',gram_log(r,c,ell,top).str(12),
              'G sum abs(lambda) /R <=',mass_log(r,c,ell,top).str(12),flush=True)
