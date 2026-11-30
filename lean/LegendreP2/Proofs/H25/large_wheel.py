"""Generate the 2310-wheel witnesses for the frozen rows, in decreasing L."""
from fractions import Fraction as Q
from math import ceil, floor, gcd
from pathlib import Path
import argparse
from cost_rows import exp_bound, read_rows, wheel_method, write_tsv

HERE = Path(__file__).resolve().parent
M = 2310
prefix = [0]
for j in range(2*M):
    prefix.append(prefix[-1] + (gcd(M, j) == 1))
CAP = [max(prefix[s+b]-prefix[s] for s in range(M)) for b in range(M)]


def passes(par, cell):
    low, high, tau, a, _, delta, eps, _, _ = par
    u, v, fee = cell.lo, cell.hi, cell.height
    U = (2*(1+eps)/tau-1)/3
    # A width beyond one period has a different price theorem.
    if (Q(1,2)-tau*u)*high > 8 or u+2*a < 1 or 3 > tau*a*low:
        return False
    if not (0 < tau and 0 < low and 0 < delta < 1 and 0 <= a and
            0 <= u <= v and tau*v <= Q(1,2) and u <= U and
            0 <= 9*(U-Q(1,3)) and u-(1-U)/2 <= 9*(U-Q(1,3))*u*u and 0 <= fee):
        return False
    xl = Q(floor(10000*2*(1-delta)*exp_bound((Q(1,2)-tau*v)*low,16,False)),10000)
    bu = ceil(2*(1-delta)*exp_bound((Q(1,2)-tau*u)*high,16,True))
    price = (U-u)*tau*high
    return bu < M and all(price*CAP[b] <= fee*max(xl,b-1) for b in range(ceil(xl),bu+1))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--row', type=int, choices=range(17,39))
    p.add_argument('--emit',action='store_true')
    args=p.parse_args()
    rows=read_rows()
    treefile = HERE/'payment_trees.tsv'
    import csv
    with treefile.open(encoding='utf8') as stream:
        treelines=list(csv.DictReader(stream,delimiter='\t'))

    tree={(int(line['row1']),int(line['cell0'])) for line in treelines}
    result=[]
    for row in ([args.row] if args.row else range(38,16,-1)):
        par, _, cells=rows[row-1]
        idx=[j for j,e in enumerate(cells) if not e.recipe and (row,j) not in tree
             and wheel_method(par,e)=='wheel_open' and passes(par,e)]
        print(row,len(idx),idx,flush=True)
        if args.emit and idx:
            indices=', '.join(map(str,idx))
            (HERE/f'LargeWheelRow{row}.lean').write_text(f'''import LegendreP2.Proofs.H25.LargeWheel

/-! S9 §5. New modulus-2310 payments on one-based row {row}. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25

def largeIndices{row} : List ℕ := [{indices}]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem largeChecked{row} : largeIndices{row}.all (largeAt {row-1}) = true := by decide +kernel

theorem largePaid{row} (j : ℕ) (hj : j ∈ largeIndices{row}) :
    ∃ c, (packedRow {row-1}).codes[j]? = some c ∧ ∀ n : ℕ, 1 ≤ n →
      (frozenRow {row-1}).band.Contains (logX n) → singletonPaid (frozenRow {row-1}).band n (rowStep {row-1} c) :=
  largeAt_sound _ _ (List.all_eq_true.mp largeChecked{row} j hj)

end LegendreP2.Proofs.H25
''', encoding='utf8')
        result.extend(dict(row=row,j=j) for j in idx)
    if not args.row:
        write_tsv('large_wheel_indices.tsv',result)


if __name__=='__main__':
    main()
