"""Finite rough-count fallback when the S8 61-prime-cutoff table is ineligible."""
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, prod

import smooth_general as gen

original = gen.wheel_density


@lru_cache(maxsize=8)
def small_wheel(cut):
    m = prod(p for p in (2,3,5,7,11,13) if p<=cut)
    count = [0]
    for i in range(2*m):
        count.append(count[-1]+(gcd(i,m)==1))
    discrepancy = [m*count[i]-i*count[m] for i in range(m)]
    # Before and after a jump in a real interval an additional rho is sufficient.
    return m,count,Q(max(discrepancy)-min(discrepancy)+count[m],m)


@lru_cache(maxsize=80000)
def adaptive_wheel(smooth,tau,L,stop,v,delta):
    if smooth>=61:
        return original(smooth,tau,L,stop,v,delta)
    assert tau*v<Q(1,2)
    if smooth>=19:
        return gen.smooth_upper(smooth,gen.wheel.MAX_K,tau,L,stop,v,delta)
    m,pre,osc = small_wheel(smooth)
    h = gen.ball(2*(1-delta))*gen.ball((Q(1,2)-tau*v)*L).exp()
    return gen.ball(tau*stop)*(gen.ball(Q(pre[m],m))+gen.ball(osc)/h)


def install():
    gen.wheel_density = adaptive_wheel
