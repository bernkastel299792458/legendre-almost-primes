"""Lower Rosser factor with a finite, direction-sensitive potential ratio."""
from fractions import Fraction as Q
from functools import lru_cache
from flint import arb, ctx
from main_s5 import S5_END, S5_GRID, S5_SCALE, S5_DEPTH, ball, s5_h, s5_ceil


@lru_cache(maxsize=8)
def even_envelope(num,den,precision):
    assert precision==ctx.prec
    k, q, e=ball(Q(num,den)),arb('0.99'),arb(1).exp()
    assert (k-1)*4*e/3+k*(1-1/(18*e)) < q
    assert 3*k*(k-1)+k*k*(1-1/(9*e)) < q
    g,scale=S5_GRID,S5_SCALE
    sums=[0]*(16*g+1)
    layer=[0]*(3*g+1)
    for j in range(g,3*g):
        layer[j]=s5_ceil(scale*(3*num*g-den*j),den*j)
    for depth in range(2,S5_DEPTH+1):
        prev=layer
        layer=[0]*((depth+2)*g+1)
        run=0
        first=(2 if depth%2==0 else 3)*g
        for j in range(len(layer)-1,first-1,-1):
            now=prev[j-g]
            run+=now
            layer[j]=s5_ceil((num-den)*now*j+num*run,den*j)
        if depth%2:
            base=layer[3*g]
            for j in range(g,3*g):
                layer[j]=s5_ceil(3*g*num*base,den*j)
        else:
            for j in range(min(len(sums),len(layer))):
                sums[j]+=layer[j]
    norm=arb(0)
    for i in range(2,S5_DEPTH+2):
        norm=norm.max(arb(layer[i*g])/(scale*s5_h(arb(i+1))))
    return sums,norm*q**2/(1-q*q)


def finite_factor(primes,upper_int,start=S5_END):
    product=arb(1)
    record=k=arb(0)
    for t in primes:
        p=int(t)
        if p>upper_int:
            break
        if p==2:
            continue
        if p>=start:
            before=arb(p).log()*product
            record=record.max(before)
            k=k.max(record/(before*(p-1)/p))
        product*=arb(p-1)/p
    assert upper_int>=start
    den=10**8
    num=int((k*den).upper().ceil().unique_fmpz())
    assert Q(num,den)<=Q(100027,100000)
    print('finite potential ratio',k.str(15),'envelope K=',num,'/',den)
    # Use a coarser integer numerator/denominator only if it is exactly equivalent.
    frac=Q(num,den)
    sums,tail=even_envelope(frac.numerator,frac.denominator,ctx.prec)
    def lower(s):
        assert 2<=s<=16
        return 1-arb(sums[(s*S5_GRID).__floor__()])/S5_SCALE-tail*s5_h(ball(s))
    return lower
