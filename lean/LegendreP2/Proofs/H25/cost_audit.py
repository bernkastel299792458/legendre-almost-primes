"""Audit packed prefix data and row partitions independently of prefix_rows.find."""
from collections import Counter, defaultdict
from bisect import bisect_left
from fractions import Fraction as Q
from functools import cache
from math import ceil, factorial, gcd, isqrt
import re

from cost_jobs import HERE, read_tsv
from cost_rows import ball, ctx, read_rows

B = 10**12


def read_bank():
    src = (HERE/"PrefixBank.lean").read_text("utf-8")
    bank = {}
    previous = []
    capacities = [Q(17**k,16**k) for k in range(512)]
    for cap in capacities:
        err = int(min(32*B/cap,1024*B/cap**2))+1
        previous.append((max(0,B-err),B+err))
    for name, digits in re.findall(r"def entries(\d+) := decode #\[([^\]]+)\]",src):
        p = int(name)
        assert all(p%d for d in range(2,isqrt(p)+1))
        words = [int(w.strip(),16) for w in digits.split(",")]
        pairs = []
        for word in words:
            for _ in range(16):
                word, item = divmod(word,2**96)
                hi,lo = divmod(item,2**48)
                pairs.append((lo,hi))
            assert word==0
        shift=next(i for i,c in enumerate(capacities) if c>=p)
        assert len(pairs)==512
        for k,(lo,hi) in enumerate(previous):
            if k < shift:
                assert pairs[k]==(0,hi)
            else:
                a,b = previous[k-shift]
                assert pairs[k]==(max(0,lo-(b//p+1)),max(0,hi-a//p))
        bank[p] = previous = pairs
    assert list(bank)==[p for p in range(2,max(bank)+1) if all(p%d for d in range(2,isqrt(p)+1))]
    return bank,capacities


@cache
def lower_exp16(x):
    pieces = max(1,ceil(abs(x)))
    y = x/pieces
    # expPoint 16 sums 17 terms through degree 16.
    center = sum((y**k/factorial(k) for k in range(17)), Q(0))
    return max(Q(0),center-Q(2,factorial(17)))**pieces


def indices(text):
    for part in text.split(","):
        bounds = list(map(int,part.split("..")))
        yield from range(bounds[0],bounds[-1]+1)


def check_leaf(bank, caps, par, e, l, h, p, k):
    _,_,tau,a,_,delta,eps,_,_=par
    U=(2*(1+eps)/tau-1)/3
    V=(1-U)/2
    curve=9*(U-Q(1,3))
    assert 0<l and 0<tau and Q(1,5)<=delta<=Q(1,2) and 0<=a
    assert 0<=e.lo<=e.hi and 0<=Q(1,2)-tau*e.hi and curve>=0
    assert 0<=k<512 and p<lower_exp16(tau*a*l)
    assert caps[k]<=64*(1-delta)*lower_exp16((Q(1,2)-tau*e.hi)*l)
    amplitude=U-V-min(U-V,e.lo-V,curve*e.lo**2)
    assert amplitude*bank[p][k][1]*tau*h<=B*e.height


def check_slab(bank,caps,par,e,tree):
    tokens=re.findall(r"\(\.split|\(\.leaf|\d+|\)",tree)
    it=iter(tokens)
    def visit(l,h):
        kind=next(it)
        if kind=="(.leaf":
            p,k=int(next(it)),int(next(it))
            check_leaf(bank,caps,par,e,l,h,p,k)
            result=0,1
        else:
            assert kind=="(.split"
            mid=(l+h)/2
            a,b=visit(l,mid)
            c,d=visit(mid,h)
            result=1+max(a,c),b+d
        assert next(it)==")"
        return result
    result=visit(*par[:2])
    assert next(it,None) is None
    return result


def check_2310_obstacles(rows):
    # Independent evaluation of the obstruction points using Arb and the
    # sorted residues. A maximizing interval can start at its first unit.
    ctx.prec=192
    (l,h,tau,_,_,delta,eps,_,_),_,cells=rows[-1]
    U=(2*(1+eps)/tau-1)/3
    period=2310
    hits=[v for v in range(2*period) if gcd(v,period)==1]
    starts=bisect_left(hits,period)
    @cache
    def cap(b):
        return max(bisect_left(hits,s+b)-k for k,s in enumerate(hits[:starts]))
    tested=Counter()
    for rec in read_tsv(HERE/"refined_2310.tsv"):
        if rec["result"]=="certified_subdivision":
            continue
        e=cells[int(rec["j"])]
        L,t=Q(rec["L"]),Q(rec["t"])
        assert l<L<h and e.lo<t<e.hi and not e.recipe
        width=ball(2*(1-delta))*ball((Q(1,2)-tau*t)*L).exp()
        b=int(width.ceil().unique_fmpz())
        assert int(rec["b"])==b
        if b>=period:
            assert rec["result"]=="width_exceeds_period"
        else:
            ratio=ball((U-t)*tau*L*cap(b)/e.height)/width
            assert ratio>1 and int((ratio*10**9).floor().unique_fmpz())==int(rec["ratio_floor_1e9"])
            assert rec["result"]=="fee_exceeds_height"
        tested[rec["result"]]+=1
    assert tested=={"width_exceeds_period":82,"fee_exceeds_height":89}
    return tested


def main():
    bank,caps=read_bank()
    rows=read_rows()
    verified=set()
    by_kind=Counter()
    slab_leaves=0
    for slab,file in [(False,"prefix_indices.tsv"),(True,"prefix_slab_indices.tsv")]:
        for rec in read_tsv(HERE/file):
            i,j = int(rec["row"]),int(rec["j"])
            par,_,cells=rows[i-1]
            e=cells[j]
            branch="square" if e.recipe else "wheel"
            assert branch==rec["branch"]
            stage="replay_prefix_"+("slab_" if slab else "")+branch
            assert (i,j,stage) not in verified
            if slab:
                depth,leaves=check_slab(bank,caps,par,e,rec["tree"])
                assert (depth,leaves)==(int(rec["depth"]),int(rec["leaves"]))
                slab_leaves+=leaves
            else:
                check_leaf(bank,caps,par,e,*par[:2],int(rec["prime"]),int(rec["capacity"]))
            by_kind[stage]+=1
            verified.add((i,j,stage))
    actual=set()
    prefix_set=set()
    conditional=set()
    refined=set()
    totals=Counter()
    for rec in read_tsv(HERE/"cost_jobs.tsv"):
        i=int(rec["row1"])
        ids=list(indices(rec["zero_based_inclusive"]))
        assert len(ids)==int(rec["count"])
        if rec["stage"]=="replay_refined_2310":
            assert i==38
            refined.update(ids)
        if i==38 and rec["stage"]=="supply_wheel_witness":
            lp=set(indices(rec["conditional_lp38"])) if rec["conditional_lp38"] else set()
            rest=set(indices(rec["complement_lp38"])) if rec["complement_lp38"] else set()
            assert lp.isdisjoint(rest) and lp|rest==set(ids)
            conditional|=lp
        for j in ids:
            assert (i,j) not in actual
            actual.add((i,j))
            if rec["stage"].startswith("replay_prefix_"):
                prefix_set.add((i,j,rec["stage"]))
        totals[rec["stage"]]+=len(ids)
    assert actual=={(i,j) for i in range(17,39) for j in range(len(rows[i-1][2]))}
    assert prefix_set==verified
    all_lp={int(r["j"]) for r in read_tsv(HERE/"cost_lp_domains.tsv")}
    assert refined=={int(r["j"]) for r in read_tsv(HERE/"refined_2310.tsv")
                     if r["result"]=="certified_subdivision"}
    assert len(all_lp)==81 and len(refined)==5 and refined<=all_lp
    assert conditional==all_lp-refined and len(conditional)==76
    print("independent interior point checks",dict(check_2310_obstacles(rows)))
    print(f"recomputed {len(bank)} prime transitions, {512*len(bank)} rational/integer slots")
    print("replayed",dict(by_kind),"slab leaves",slab_leaves)
    print("R38 conditional LP indices",len(conditional))
    print("disjoint union",len(actual),"indices;",dict(sorted(totals.items())))


if __name__ == "__main__":
    main()
