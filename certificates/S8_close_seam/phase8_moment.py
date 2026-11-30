"""Uniform first-moment pricing using exact periodic primitives, merged before summing."""
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm, prod, gcd

from flint import arb, ctx
import smooth_moment as smooth

PRIMES = smooth.PRIMES
MASKS = smooth.MASKS
ball = smooth.ball


@lru_cache(maxsize=1)
def integrated_matrix():
    matrix = []
    for s in MASKS:
        row = []
        for t in MASKS:
            local = [(p, -p if (s^t) >> i & 1 else p*(p-2))
                     for i,p in enumerate(PRIMES) if (s|t) >> i & 1]
            period = prod(p for p,_ in local)
            mu = Q(prod(Q(p+c,p) for p,c in local))
            d = [Q(0)]
            for j in range(1,period+1):
                d.append(d[-1]-mu+prod(1+c for p,c in local if j%p==0))
            assert d[-1]==0
            mean0 = sum(d[:-1])/period
            starts = [Q(0)]
            maxima = [Q(0)]
            for v in d[:-1]:
                slope = v-mean0+mu/2
                if 0<slope<mu:
                    maxima.append(starts[-1]+slope*slope/(2*mu))
                starts.append(starts[-1]+v-mean0)
            assert starts[-1] == 0
            osc = max(max(starts),max(maxima))-min(starts)
            num = 8*osc
            old = prod(1+p*abs(c) for p,c in local)
            assert num <= old
            den = prod((1+p*p)**(((s >> i)&1)+((t >> i)&1))
                       for i,p in enumerate(PRIMES))
            row.append(num/den)
        matrix.append(row)
    return matrix


@lru_cache(maxsize=4)
def coeffs(prec):
    # Class majorants are smooth_moment's proof with the new nonnegative kernel.
    density = Q(48,210)
    count = 0
    deviations = [Q(0)]
    for k in range(1,211):
        deviations.append(count-density*k)
        count += int(gcd(k,210)==1)
        deviations.append(count-density*k)
    osc = max(deviations)-min(deviations)
    cutoff = 10080
    flag = bytearray([1])*(cutoff+1)
    h1,ha = arb(1),arb(1)
    for p in range(2,cutoff+1):
        if flag[p]:
            flag[p*p::p]=bytes(len(flag[p*p::p]))
            if p>7:
                cp = ball(Q(p+1,p*(p-1)))
                h1 *= 1+cp/p
                ha *= 1+cp/arb(p).root(4)
    inflation = 1+arb(2)/cutoff
    h1 *= (inflation/cutoff).exp()
    ha *= (4*inflation/arb(cutoff).root(4)).exp()
    rows = []
    for s in MASKS:
        m = smooth.mask_product(s,lambda p:p)
        a = ball(smooth.mask_product(s, lambda p:Q(p*p+1,p*p*(p-1))))
        rows.append((a*ball(density)*h1/2,a*ball(osc)*ha*arb(m)**ball(Q(3,4))))
    res = [arb(0),arb(0),arb(0)]
    matrix = integrated_matrix()
    for s,(a,b) in enumerate(rows):
        for t,(c,d) in enumerate(rows):
            k = ball(matrix[s][t])
            res[0] += a*c*k
            res[1] += (a*d+b*c)*k
            res[2] += b*d*k
    return res


def analytic(logr):
    a,b,c = coeffs(ctx.prec)
    y = (-3*logr/4).exp()
    return a+y*(b+y*c)


@lru_cache(maxsize=1)
def finite():
    limit,scale = 1<<17,1<<24
    weights = [1]*(limit+1)
    denoms = [1]*(limit+1)
    free = bytearray([1])*(limit+1)
    masks = bytearray(limit+1)
    for p in range(2,limit+1):
        if weights[p]!=1:
            continue
        for k in range(p,limit+1,p):
            weights[k] *= p*p+1
            denoms[k] *= p-1
            if p in PRIMES:
                masks[k] |= 1<<PRIMES.index(p)
        free[p*p::p*p]=bytes(len(free[p*p::p*p]))
    matrix=integrated_matrix()
    den = lcm(*(v.denominator for row in matrix for v in row))
    ikernel = [[int(v*den) for v in row] for row in matrix]
    linear = [0]*len(MASKS)
    total = 0
    maxs=[(0,1)]*limit.bit_length()
    for k in range(1,limit+1):
        if free[k]:
            w = (weights[k]*scale+denoms[k]-1)//denoms[k]
            s = masks[k]
            col=ikernel[s]
            total += w*(2*linear[s]+w*col[s])
            linear=[v+w*c for v,c in zip(linear,col)]
        i = k.bit_length()-1
        a,b = maxs[i]
        if total*b > a*k**4:
            maxs[i] = total,k**4
    return [(1 << i,Q(a,b*den*scale**2)) for i,(a,b) in enumerate(maxs)]


@lru_cache(maxsize=4)
def table(prec):
    rows = finite()
    hi = analytic(arb(rows[-1][0]).log())
    out = []
    for k,v in reversed(rows):
        hi = hi.max(ball(v))
        out.append((k,hi))
    return out


def moment_cap(logr):
    hi = analytic(logr)
    if logr<13:
        radius = logr.exp()
        for k,v in table(ctx.prec):
            if radius >= k:
                return hi.min(v)
    return hi


if __name__ == '__main__':
    ctx.prec=144
    print('moment kernel (xor 2, xor 3, both 2)', integrated_matrix()[1][0],
          integrated_matrix()[0][2],integrated_matrix()[1][1])
    for i in (1,3,5,8,12,20,30):
        print(i, smooth.moment_cap(arb(i)).str(15),moment_cap(arb(i)).str(15))
