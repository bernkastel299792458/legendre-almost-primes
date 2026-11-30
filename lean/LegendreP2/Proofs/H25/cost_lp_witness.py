"""Extract G24.WheelLP-compatible witnesses for the bounded widths of R38.

The LP row (width, denominator, integer coefficients) comes from S8.
We recalculate every signed wheel bound across all 19# translates and
check every mask inequality. No floating arithmetic is used in this
replay of the externally directed width bounds in cost_original_wheel.tsv.
"""
from bisect import bisect_left
from functools import cache
import json
from math import ceil, prod
from time import perf_counter

import numpy as np

from cost_jobs import read_tsv
from cost_rows import HALF, HERE, Q, exp_bound, read_rows, write_tsv


def main():
    start=perf_counter()
    wheel_primes=(2,3,5,7,11,13,17,19)
    W=prod(wheel_primes)
    extra=(23,29,31,37,41,43,47,53,59,61)
    src=HERE.parents[4]/"S8_close_seam"/"finite8_blocks.json"
    rows=json.loads(src.read_text("utf-8"))
    widths=[r[0] for r in rows]
    (l,h,tau,_,_,delta,eps,_,_),_,cells=read_rows()[-1]
    U=(2*(1+eps)/tau-1)/3
    V=(1-U)/2
    divisions=[]
    need=set()
    for rec in read_tsv(HERE/"cost_original_wheel.tsv"):
        if "lp19" not in rec["also_fits"].split(","):
            continue
        low=Q(rec["short_H0"])
        high=(1-delta)*Q(rec["high"])
        e=cells[int(rec["j"])]
        assert (e.lo,e.hi,e.height)==tuple(Q(rec[k]) for k in ("u","v","height"))
        assert not e.recipe
        amp=U-V-min(U-V,e.lo-V,9*(U-Q(1,3))*e.lo**2)
        assert amp*tau*h==Q(rec["amp_tau_stop"])
        assert low<=2*(1-delta)*exp_bound((HALF-tau*e.hi)*l,16,False)
        assert 2*(1-delta)*exp_bound((HALF-tau*e.lo)*h,16,True)<=high
        assert 0<low<=high<=widths[-1]
        for i in range(bisect_left(widths,low),bisect_left(widths,high)+1):
            width,cap,*_=rows[i]
            inner=max(low,widths[i-1] if i else 0)
            outer=min(high,width)
            assert inner<=outer
            fee=Q(rec["amp_tau_stop"])*cap/inner
            assert fee<=Q(rec["height"])
            need.add(i)
            divisions.append(dict(j=rec["j"],table_index=i,B=width,K=cap,
                                  H_lo=inner,H_hi=outer,fee=fee,height=rec["height"]))

    good=np.ones(W,dtype=np.int8)
    for p in wheel_primes:
        good[::p]=0
    pre=np.r_[np.int32(0),np.tile(good,2).cumsum(dtype=np.int32)]
    assert len(pre)==2*W+1 and 2*W<2**31 and int(pre[W])==prod(p-1 for p in wheel_primes)
    extrema=[]

    @cache
    def extreme(k):
        q,r=divmod(k,W)
        dif=pre[r:r+W]-pre[:W]
        minimum=q*int(pre[W])+int(dif.min())
        maximum=q*int(pre[W])+int(dif.max())
        extrema.append(dict(width=k,lower=minimum,upper=maximum))
        return minimum,maximum

    weights=[]
    for i in sorted(need):
        width,cap,den,terms=rows[i]
        test=[0]*(1<<len(extra))
        price=0
        for mask,a in terms:
            assert a and test[mask]==0
            test[mask]=a
            support=[p for k,p in enumerate(extra) if mask & (1<<k)]
            d=prod(support)
            km=width//d
            kp=ceil(Q(width,d))
            # The zero/trivial side suffices and saves a second translate scan.
            lower=0 if a>0 else extreme(km)[0]
            upper=kp if a<0 else extreme(kp)[1]
            price+=a*(upper if a>0 else lower)
            weights.append(dict(table_index=i,B=width,K=cap,D=den,mask=mask,
                                numerator=a,divisor=d,support=",".join(map(str,support)),
                                floor_width=km,ceil_width=kp,lower=lower,upper=upper))
        for i_prime in range(len(extra)):
            bit=1<<i_prime
            for mask in range(len(test)):
                if mask & bit:
                    test[mask]+=test[mask^bit]
        assert test[0]>=den and min(test[1:])>=0 and price//den==cap
    write_tsv("cost_lp_domains.tsv",divisions)
    write_tsv("cost_lp_weights.tsv",weights)
    write_tsv("cost_lp_extrema.tsv",sorted(extrema,key=lambda r:r["width"]))
    emit_lean(need,rows,divisions)
    print("proved externally:",len({d["j"] for d in divisions}),"cells,",len(divisions),
          "width pieces,",len(need),"LP widths,",len(weights),"nonzero terms,",
          len(extrema),"periodic scans of",W,"translates;",round(perf_counter()-start,3),"s")


def emit_lean(need,rows,divisions):
    index=sorted(need)
    table=", ".join(f"({rows[i][0]},{rows[i][1]})" for i in index)
    jobs=[]
    for j in sorted({int(r["j"]) for r in divisions}):
        group=[r for r in divisions if int(r["j"])==j]
        lower,upper=group[0]["H_lo"],group[-1]["H_hi"]
        first=index.index(group[0]["table_index"])
        assert [r["table_index"] for r in group]==index[first:first+len(group)]
        jobs.append(f"⟨{j}, {first}, {len(group)}, {lower}, {upper}⟩")
    job_text=",\n  ".join(jobs)
    out=f"""import LegendreP2.Proofs.H25.LPWidths

/-! S9 §5, FINITE8 LP block counts. The kernel checks the complete width
coverage and the exact frozen prices for 81 indices. The shared translated
integer caps remain an explicit hypothesis. Generated by cost_lp_witness.py. -/
namespace LegendreP2.Proofs.H25

def lpTable38 : List (ℕ × ℕ) := [{table}]

def lpJobs38 : List LPWidthJob := [
  {job_text}]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem lpWidths38Checked : lpJobs38.all (fun w => w.atIndex lpTable38 37) = true := by
  decide +kernel

theorem lpWidths38Paid (counts : LPCounts lpTable38) (j : ℕ)
    (hj : j ∈ lpJobs38.map LPWidthJob.index) : PaidIndex 37 j := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hj
  exact w.paid counts 37 (List.all_eq_true.mp lpWidths38Checked w hw)

end LegendreP2.Proofs.H25
"""
    target=HERE/"LPWidthsRow38.lean"
    if not target.exists() or target.read_text(encoding="utf-8")!=out:
        target.write_text(out,encoding="utf-8")


if __name__=="__main__":
    main()
