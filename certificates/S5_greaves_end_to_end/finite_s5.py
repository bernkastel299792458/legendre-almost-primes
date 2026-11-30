"""Finite Gram surplus, with lower strict endpoint convention."""
from fractions import Fraction as Q
from functools import lru_cache
from flint import arb, ctx
import math

@lru_cache(maxsize=2)
def gram_surplus_table(prec):
    # For every k < R <= k+1, the strict prefix includes 1,...,k.
    limit=1<<18
    phi=list(range(limit+1))
    sf=bytearray([1])*(limit+1)
    for p in range(2,limit+1):
        if phi[p]!=p:
            continue
        for k in range(p,limit+1,p):
            phi[k]-=phi[k]//p
        if p*p<=limit:
            sf[p*p::p*p]=bytes(limit//(p*p))
    scale=1<<48
    lower=[None]*limit.bit_length()
    acc=0
    for k in range(1,limit):
        if sf[k]:
            acc+=scale//phi[k]
        j=k.bit_length()-1
        value=arb(acc)/scale-arb(k+1).log()
        lower[j]=value if lower[j] is None else lower[j].min(value)
    tail=arb('1.332')-12/arb(limit).root(3)
    rows=[]
    for j in reversed(range(limit.bit_length())):
        if lower[j] is not None:
            tail=tail.min(lower[j])
        rows.append((1<<j,tail))
    return rows

def gram_surplus(logR):
    size=logR.exp()
    for cutoff,val in gram_surplus_table(ctx.prec):
        if size>cutoff:
            return val
    return arb(0)
