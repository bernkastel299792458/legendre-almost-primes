"""Directed H23-style integer prices for all seven L7 hybrid rows.

Common prime-prefix states have 104 dyadic capacities and scale 10^12.
For each closed 1/32 L cell, prove lower numerical prices with the sieve
ending at ceil(Z_max). Mark only primes that remain inside the marked band
throughout the cell. Geometry endpoints and floor(10^6 log p) use Arb.
This does not prove the extended H23 recurrence in Lean.
"""
import argparse
from collections import defaultdict
from fractions import Fraction as Q
from math import floor, isqrt
import re

import numpy as np
from flint import arb, ctx

from cost_rows import HERE, LIB, exp_integer, read_rows, write_tsv


B = 10**12
S = 10**6
GRID = 4096


def primes_through(end):
    sieve = np.ones(end+1,dtype=bool)
    sieve[:2] = False
    for p in range(2,isqrt(end)+1):
        if sieve[p]:
            sieve[p*p::p] = False
    return np.flatnonzero(sieve)


def prime_log_down(p):
    ans = (arb(int(p)).log()*S).floor().unique_fmpz()
    if ans is None:
        raise ArithmeticError(f"ambiguous log at prime {p}")
    return int(ans)


def advance(lo,hi,p):
    s = (p-1).bit_length()
    # The integer bounds are nonnegative, with upper <= 33*10^12+1
    # since each update only decreases it.
    next_upper = hi[s:]-lo[:-s]//p
    lo[s:] = np.maximum(0, lo[s:]-(hi[:-s]//p+1))
    lo[:s] = 0
    hi[s:] = np.maximum(0, next_upper)


def main(width=104, require_coverage=True, save=True, prefixes=False):
    ctx.prec=256
    rows = read_rows()
    source = (LIB/"Proofs/G25/Positive.lean").read_text("utf-8")
    target = [tuple(map(int,m.split())) for m in re.findall(r"\| \d+ => scaled ([\d ]+)", source)]
    assert len(target)==7 and all(len(t)==5 for t in target)
    at = defaultdict(list)
    weights = {}
    for n in range(32,39):
        (ll,rr,tau,a,b,delta,eps,_,_), _, _ = rows[n-1]
        assert Q(1,5)<=delta<=Q(1,2)
        U = (2*(1+eps)/tau-1)/3
        V = (1-U)/2
        W = U-V
        assert 0 <= V < a < b < U and 0 < 9*(U-Q(1,3))
        weights[n] = np.array([int(max(0,min(W,Q(g,GRID)-V,9*(U-Q(1,3))*Q(g,GRID)**2))*S)
                               for g in range(GRID+1)],dtype=np.int64)
        for j in range(int((rr-ll)*32)):
            l,r = ll+Q(j,32), ll+Q(j+1,32)
            top = exp_integer(tau*b*r,ceil=True)
            at[top].append((n,j,l,r,tau,a,b,delta,W))
    primes = primes_through(max(at))
    if prefixes:
        # Even before the first geometric endpoint, no independent prefix
        # packet has more than 1024 primes. A worker can start with the
        # preceding literal and return the implication between two states.
        for stop in range(1024,len(primes)+1,1024):
            at.setdefault(int(primes[stop-1])+1,[])
    logq = np.fromiter((prime_log_down(p) for p in primes),dtype=np.int64)
    err = np.array([1+min((B*32)//2**k,(B*1024)//2**(2*k)) for k in range(width)],dtype=np.int64)
    lo = np.maximum(0,B-err)
    hi = B+err
    idx = 0
    records = []
    checkpoints = []
    for top,slabs in sorted(at.items()):
        end = int(np.searchsorted(primes,top))
        while idx < end:
            advance(lo,hi,int(primes[idx]))
            idx += 1
        if prefixes:
            # In each 96-bit digit, the low endpoint occupies the low 48 bits.
            # Capacity k is stored at offset 96*k. Consecutive rows certify
            # independent, composable transitions between literal arrays.
            assert max(hi)<2**48 and min(lo)>=0 and np.all(lo<=hi)
            packed = sum((int(lo[k]) + (int(hi[k])<<48))<<(96*k) for k in range(width))
            previous = checkpoints[-1] if checkpoints else dict(top=0,prime_count=0)
            checkpoints.append(dict(top=top, previous_top=previous["top"], prime_count=idx,
                                    new_primes=idx-previous["prime_count"],
                                    module=f"FutureHybridPrefix{(idx-1)//1024+1:02d}",
                                    width=width, packed=hex(packed)))
        for n,j,l,r,tau,a,b,delta,W in slabs:
            n_min = exp_integer(l/2,ceil=False)
            H32 = 64*(1-delta)*n_min
            cap = min(width-1,int(H32).bit_length()-1)
            assert 2**cap<=H32
            root = W*tau*l*Q(int(lo[cap]),B)
            lowp = exp_integer(tau*a*r,ceil=True)
            upp = exp_integer(tau*b*l,ceil=True)
            first,last = map(int,np.searchsorted(primes,[lowp,upp]))
            ps = primes[first:last]
            # d/H <= threshold means 2^k*d <= 32H, checked with integers.
            lower = np.full(last-first,lo[0],dtype=np.int64)
            for k in range(1,cap+1):
                bound = int(H32/(2**k))
                if bound < lowp:
                    break
                count = len(ps) if bound>=upp else int(np.searchsorted(ps,bound,side="right"))
                lower[:count] = lo[k]
            # logq/S <= log p and t is frozen downward on a 1/4096 mesh.
            ell = tau*r
            mult = GRID*ell.denominator
            assert int(logq[-1])*mult < 2**63
            mesh = (logq[first:last]*mult)//(S*ell.numerator)
            assert np.all((0<=mesh) & (mesh<=GRID))
            coeff = weights[n][mesh]
            assert int(lower.max())*int(coeff.max()) < 2**63
            terms = (lower*coeff)//ps
            # Exact integer sum: at worst len(ps)*max(terms).
            if len(ps)*int(terms.max()) < 2**63:
                subtotal = int(np.sum(terms,dtype=np.int64))
            else:
                subtotal = sum(map(int,terms))
            marked = tau*l*Q(subtotal,B*S)
            root_main,root_fee,mark_main,mark_fee,_ = target[n-32]
            root_gap = root-Q(root_main-root_fee,10**14)
            mark_gap = marked-Q(mark_main-mark_fee,10**14)
            if require_coverage:
                assert min(root_gap,mark_gap)>0,(n,j,root_gap,mark_gap)
            records.append(dict(row1=n,j=j,lo=l,hi=r,top=top,pi_lt_top=idx,n_min=n_min,root_k=cap,
                                mark_lo=lowp,mark_stop=upp,marked_primes=len(ps),
                                root_lower=root,marked_lower=marked,root_gap=root_gap,marked_gap=mark_gap))
    records.sort(key=lambda r:(-r["row1"],r["j"]))
    assert len(records)==800
    if save:
        write_tsv("cost_hybrid_cells.tsv",records)
    if prefixes:
        write_tsv("cost_hybrid_prefixes.tsv",checkpoints)
    summary = []
    for n in range(38,31,-1):
        items = [r for r in records if r["row1"]==n]
        summary.append(dict(row1=n,cells=len(items),max_top=max(r["top"] for r in items),
                            max_prefix=max(r["pi_lt_top"] for r in items),
                            max_k=max(r["root_k"] for r in items),
                            min_root_gap_1e9=floor(10**9*min(r["root_gap"] for r in items)),
                            min_marked_gap_1e9=floor(10**9*min(r["marked_gap"] for r in items))))
    if save:
        write_tsv("cost_hybrid.tsv",summary)
        jobs = [dict(row1=r["row1"], hybrid_i=r["row1"]-32, branch=c.lower(),
                     first_j=0, last_j=r["cells"]-1, max_prefix=r["max_prefix"],
                     module=f"FutureHybrid{r['row1']}{c}",
                     target=f"forall j, HybridCellBound {r['row1']-32} j .{c.lower()}")
                for r in summary for c in ("Root","Marked")]
        write_tsv("cost_hybrid_jobs.tsv",jobs)
    for r in summary:
        print(*r.values(),sep="\t")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--compare-width", type=int, choices=range(82,105),
                     help="print prices with a different width, without altering the 104-wide receipts")
    cli.add_argument("--prefixes", action="store_true",
                     help="also emit packed capacity vectors for independent prefix jobs")
    a = cli.parse_args()
    if a.compare_width:
        main(width=a.compare_width, require_coverage=False,save=False)
    else:
        main(prefixes=a.prefixes)
