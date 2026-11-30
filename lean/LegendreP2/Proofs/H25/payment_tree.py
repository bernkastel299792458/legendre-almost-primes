"""Generate extra singleton witnesses on the G25 frozen grid.

Only split cells rejected by both original unsplit tests. --rows uses one-based
row numbers, in descending order. Search uses floats, then every selected leaf
is replayed with the exact rational G25 exp enclosure before Lean emission.
"""
from __future__ import annotations

import argparse
import csv
import math
import sys
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path

OUT = Path(__file__).resolve().parent
ROOT = OUT.parents[3]
sys.path.insert(0, str(ROOT.parent / "G25_s9join"))
from generate_receipts import source_rows
from wheel_dispatch import short_check
from wheel_profile import CAP, profile


def witness(row, cell, depth):
    left, right, tau, a, _, delta, eps, _, _ = row
    u, v = Q(cell["lo"]), Q(cell["hi"])
    height = Q(cell["main_hi"]) + Q(cell["fee_hi"])
    U = (2 * (1 + eps) / tau - 1) / 3
    if (2*a + u < 1 or (Q(1,2)-tau*u)*right > 6 or tau*a*left < 3
            or u-(1-U)/2 > 9*(U-Q(1,3))*u*u):
        return None
    if short_check(row, cell) or profile(row, {**cell, "main_hi": height}):
        return None
    t, A, H, d = map(float, (tau, U, height, delta))

    def fast(l, h, x, y):
        low = 2*(1-d)*math.exp((0.5-t*y)*l)
        high = 2*(1-d)*math.exp((0.5-t*x)*h)
        if math.ceil(high) > 128:
            return False
        return all((A-x)*t*h*CAP[k] <= H*max(low,k-1)
                   for k in range(math.ceil(low), math.ceil(high)+1))

    @lru_cache(None)
    def search(l, h, x, y, k):
        if fast(l, h, x, y):
            return 1, "profile"
        if not k or any(not fast(z,z,w,w) for z in (l,h) for w in (x,y)):
            return None
        candidates = []
        for tag, halves in (
            ("slab", ((l,(l+h)/2,x,y), ((l+h)/2,h,x,y))),
            ("cut", ((l,h,x,(x+y)/2), (l,h,(x+y)/2,y))),
        ):
            a = search(*halves[0], k-1)
            if a is None:
                continue
            b = search(*halves[1], k-1)
            if b is not None:
                candidates.append((a[0]+b[0], (tag,a[1],b[1])))
        return min(candidates, key=lambda item: item[0], default=None)

    found = search(*map(float, (left,right,u,v)), depth)
    if not found:
        return None
    size, tree = found

    def exact(l,h,x,y,tr):
        if tr == "profile":
            proxy = {**cell, "lo": x, "hi": y, "main_hi": height}
            return 2*a+x >= 1 and profile([l,h,*row[2:]], proxy)
        tag, lo, hi = tr
        if tag == "slab":
            return exact(l,(l+h)/2,x,y,lo) and exact((l+h)/2,h,x,y,hi)
        return exact(l,h,x,(x+y)/2,lo) and exact(l,h,(x+y)/2,y,hi)

    if exact(left,right,u,v,tree):
        return size, tree
    return None


def lean_expr(t):
    if t == "profile":
        return ".profile"
    return f"(.{t[0]} {lean_expr(t[1])} {lean_expr(t[2])})"


def source(row, result):
    label = f"{row:02d}"
    pairs = ",\n  ".join(f"({j}, {lean_expr(tree)})" for j, _, tree in result)
    return f"""import LegendreP2.Proofs.H25.Payment

/-! S9 §5. Additional singleton payments in one-based row {row}.
Generated from the frozen grid by payment_tree.py. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25

def paymentTrees{label} : List (ℕ × PaymentTree) := [
  {pairs}]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem paymentChecked{label} :
    paymentTrees{label}.all (fun p => indexedPayment {row-1} p.1 p.2) = true := by
  decide +kernel

theorem paymentPaid{label} (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ paymentTrees{label}) :
    ∃ c, (packedRow {row-1}).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow {row-1}).band.Contains (logX n) →
        singletonPaid (frozenRow {row-1}).band n (rowStep {row-1} c) :=
  indexedPayment_sound {row-1} j t (List.all_eq_true.mp paymentChecked{label} (j,t) mem)

end LegendreP2.Proofs.H25
"""


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--rows", type=int, nargs="+", default=list(range(38,16,-1)))
    cli.add_argument("--depth", type=int, default=5)
    cli.add_argument("--emit", action="store_true")
    cli.add_argument("--check", action="store_true")
    cli.add_argument("--manifest", type=Path)
    cli.add_argument("--sample", action="store_true",
                     help="Replay G25's positive-debit actual-window audit on the selected cells.")
    args = cli.parse_args()
    if args.depth < 0:
        cli.error("depth must be nonnegative")
    rows = list(source_rows())
    manifest = []
    for idx in sorted(set(args.rows), reverse=True):
        if not 17 <= idx <= 38:
            cli.error("rows must lie in 17..38")
        row, cells = rows[idx-1]
        extra = []
        for j, cell in enumerate(cells):
            if cell["method"] != "wheel":
                continue
            chosen = witness(row, cell, args.depth)
            if chosen:
                extra.append((j,*chosen))
        print(idx, len(extra), sum(z[1] for z in extra), [z[0] for z in extra], flush=True)
        if args.sample and extra:
            from priority_windows import check
            if idx >= 32:
                ledger = ROOT.parent / "V10_review_skeleton" / f"low_hybrid_{row[0]}.tsv.gz"
                selector = None
            else:
                ledger = ROOT.parent / "V8_review_S9" / "outer_prices.tsv.gz"
                selector = str(idx)
            check(row[0], row[1], row[2], row[3], row[5], row[6], ledger,
                  [j for j, _, _ in extra], selector)
        manifest.extend((idx,j,k,lean_expr(t)) for j,k,t in extra)
        if extra and (args.emit or args.check):
            path = OUT / f"PaymentRow{idx:02d}.lean"
            expected = source(idx,extra)
            if args.check:
                if path.read_text(encoding="utf-8") != expected:
                    raise SystemExit(f"mismatch: {path}")
            else:
                path.write_text(expected, encoding="utf-8")
    if args.manifest:
        with args.manifest.open("w",encoding="utf-8",newline="") as f:
            w = csv.writer(f,delimiter="\t",lineterminator="\n")
            w.writerow(("row1","cell0","leaf_count","tree"))
            w.writerows(manifest)


if __name__ == "__main__":
    main()
