"""Trace the 176 original wheel cells outside the baseline Row38.known (177).

Comparisons include an independently decoded G25 frozen height. Each
positive outcome is an external certificate candidate. The source wheel
counts, suffix maxima and layer integration still need kernel interfaces.
Use --verify-blocks and --verify-tier to additionally replay the two original
tables in full, including uniform bounds outside the frozen cell's range.
"""
import argparse
from bisect import bisect_left, bisect_right
from collections import Counter
import json
import sys

from cost_jobs import read_tsv
from cost_rows import HALF, HERE, Q, ball, ctx, read_rows, write_tsv

S8 = HERE.parents[4]/"S8_close_seam"
sys.path.insert(0,str(S8))
import smooth_general as s8
from finite8_blocks import UniformDensity, verify


def directed(x, scale, upper):
    n = (x.upper()*scale).ceil() if upper else (x.lower()*scale).floor()
    k = n.unique_fmpz()
    assert k is not None
    return Q(int(k),scale)


def source_rows(filename):
    return json.loads((S8/filename).read_text(encoding="utf-8"))


def uniform_tag(rows, uniform, h):
    i = bisect_left(uniform.widths,h)
    value = uniform(h)
    def with_radius(k, text):
        return text+f",R={rows[k][2]}" if len(rows[k])==3 else text
    if i<len(rows) and value==rows[i][1]/h:
        return with_radius(i,f"width[{i}]={rows[i][0]},cap={rows[i][1]}")
    for k in range(i+1,len(rows)):
        if value==Q(rows[k][1],rows[k-1][0]):
            return with_radius(k,f"suffix[{k}]={rows[k][0]},cap={rows[k][1]},prev={rows[k-1][0]}")
    assert value==uniform.suffix[-1]
    return f"tail,Bmax={rows[-1][0]}"


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--verify-blocks",action="store_true")
    cli.add_argument("--verify-tier",action="store_true")
    args=cli.parse_args()
    ctx.prec=192
    (l,h,tau,a,_,delta,eps,_,_),_,cells=read_rows()[-1]
    U=(2*(1+eps)/tau-1)/3
    V=(1-U)/2
    smooth=s8.wheel.smooth_limit(ball(tau*a*l),s8.wheel.MAX_K)
    tier=s8.square_tiers.select(smooth)
    block_rows=source_rows("finite8_blocks.json")
    tier_rows=source_rows(f"finite8_square_{tier}.json")
    if args.verify_blocks:
        verify(block_rows)
    blocks,tiers=map(UniformDensity,(block_rows,tier_rows))
    if args.verify_tier:
        replay=s8.square_tiers.load(tier)
        assert (replay.widths,replay.caps,replay.suffix)==(tiers.widths,tiers.caps,tiers.suffix)
    open_ids=[]
    # Later disjoint extensions such as Refined2310Row38 stay in the historical sample.
    prior={"reuse","replay_subdivisions","replay_unsplit","replay_2310","replay_prefix_wheel",
           "replay_prefix_slab_wheel"}
    for job in read_tsv(HERE/"cost_jobs.tsv"):
        if job["row1"]=="38" and job["stage"] not in prior:
            for part in job["zero_based_inclusive"].split(","):
                span=list(map(int,part.split("..")))
                open_ids.extend(j for j in range(span[0],span[-1]+1) if not cells[j].recipe)
    print("outside baseline Row38.known",len(open_ids),"smooth",smooth,"tier",tier,flush=True)
    hull,cross=s8.wheel.candidates(smooth,s8.wheel.MAX_K)
    caps,pre=s8.short_counts(smooth>=100)

    def primitive(y):
        k=y.__floor__()
        return pre[k]+(y-k)*caps[k+1]

    output=[]
    for j in sorted(open_ids):
        e=cells[j]
        assert not e.recipe
        price=(U-V-min(U-V,e.lo-V,9*(U-Q(1,3))*e.lo**2))*tau*h
        y=ball((HALF-tau*e.hi)*l).exp()*2
        x=ball((HALF-tau*e.lo)*h).exp()*2
        low=directed(y,65536,False)
        high=directed(x,65536,True)
        h0=directed(y*ball(1-delta),1024,False)
        qi=1/(y*ball(1-delta))
        k=max(0,bisect_right(cross,float(qi.mid()))-1)
        A,B,W,cut,_=hull[k]
        fees={"selberg_affine":(ball(A)+qi*ball(B),f"W={W},cut={cut}"),
              "lp19":(blocks(h0),uniform_tag(block_rows,blocks,h0)),
              "square_tier":(tiers(h0),uniform_tag(tier_rows,tiers,h0))}
        if qi>ball(Q(1,5000)):
            dia=[(s8.wheel.interval_density(mod,h0),mod) for mod in (510510,9699690)]
            density=min(v for v,mod in dia)
            moduli=",".join(str(mod) for v,mod in dia if v==density)
            fees["diam19"]=(density,f"H0={h0},W={moduli}")
        if x<8191:
            width=(1-delta)*high
            c=caps[width.__ceil__()]
            levels=(primitive(high)-primitive((1-2*delta)*high))/(2*delta*high)
            fees["short_point"]=(c/((1-delta)*low),f"B={width.__ceil__()},cap={c}")
            fees["short_levels"]=(levels/((1-delta)*low),
                                   f"B={((1-2*delta)*high).__floor__()}..{high.__ceil__()},levels={levels}")
        good=[]
        for name,(fee,_) in fees.items():
            if isinstance(fee,Q):
                passed=price*fee<=e.height
            else:
                passed=ball(price)*fee<=ball(e.height)
            if passed:
                good.append(name)
        assert good,(j,e.height,{key: float(pair[0])*float(price) for key,pair in fees.items()})
        # On this row every fitted candidate has a rational fee; preserve
        # insertion order on exact ties so the categories are reproducible.
        assert all(isinstance(fees[key][0],Q) for key in good)
        primary=min(good,key=lambda key:fees[key][0])
        den=fees[primary][0]
        output.append(dict(row=38,j=j,u=e.lo,v=e.hi,height=e.height,smooth=smooth,
                           low=low,high=high,short_H0=h0,amp_tau_stop=price,
                           primary=primary,also_fits=",".join(good),
                           density=den if isinstance(den,Q) else den.str(20),
                           source=fees[primary][1]))
    write_tsv("cost_original_wheel.tsv",output)
    print("minimum fees",dict(Counter(r["primary"] for r in output)))
    print("all fitting",dict(Counter(k for r in output for k in r["also_fits"].split(","))))


if __name__=="__main__":
    main()
