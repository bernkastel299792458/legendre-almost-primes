"""Size and time model for the actual packed G25 rows. Call with Python -X utf8 -B.

No floating point enters receipt decoding or either wheel price test. The
archived Lean module times are a planning model for successful batches, not
Lean measurements of a full H25 row. The unresolved square and wheel tests
have no runtime estimate until their certificates and checkers exist.
"""
from __future__ import annotations

import csv
import math
import re
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from itertools import groupby
from pathlib import Path
from time import perf_counter

from flint import arb, ctx, fmpq


HERE = Path(__file__).resolve().parent
LIB = HERE.parent.parent
SCALE = 10**20
HALF = Q(1, 2)


@dataclass(frozen=True)
class Cell:
    lo: Q
    hi: Q
    height: Q
    recipe: int


def read_rows():
    profile = (LIB / "Skeleton/LowData.lean").read_text("utf-8")
    params = [tuple(map(Q, re.findall(r"[\d/]+", line))) for line in
              re.findall(r"^  lowDataRow (.*)$", profile, re.M)]
    data = (LIB / "Proofs/G25/DataTable.lean").read_text("utf-8")
    pattern = (r"def packed(\d+) : PackedRow where\s+grid := (\d+)\s+"
               r'recipes := \(frozenPairs% "([^"]*)"\).map decodeRadii\s+'
               r'smallLast := \d+\s+codes := \(frozenPairs% "([^"]*)"\)'
               r"\.flatMap fun p => unpackCodes (\d+) p\.1 p\.2")
    rows = []
    for (index, mesh, radii_text, chunks, radix), par in zip(
            re.findall(pattern, data), params, strict=True):
        assert int(index) == len(rows) + 1 and len(par) == 9
        grid, base = int(mesh), int(radix)
        radii = [tuple(Q(*divmod(int(v), 10**50)) for v in line.split())
                 for line in radii_text.splitlines()]
        cells = []
        edge = par[4]
        for line in chunks.splitlines():
            count, value = map(int, line.split())
            for _ in range(count):
                value, packed = divmod(value, base)
                packed, method = divmod(packed, 1000)
                packed, _ = divmod(packed, SCALE)
                packed, h = divmod(packed, 100*SCALE)
                v, u = divmod(packed, grid+1)
                cell = Cell(Q(u, grid), Q(v, grid), Q(h, SCALE), method)
                assert edge == cell.lo < cell.hi and 0 <= method <= len(radii)
                edge = cell.hi
                cells.append(cell)
            assert value == 0
        assert edge == (2*(1+par[6])/par[2]-1)/3
        rows.append((par, radii, cells))
    assert len(rows) == 38 and sum(len(c) for _, _, c in rows) == 36301
    return rows


@cache
def exp_bound(x, prec, upper):
    k = max(1, math.ceil(abs(x)))
    center = Q(0)
    for j in range(prec+1, 0, -1):
        center = 1 + x*center/(k*j)
    err = Q(2, math.factorial(prec+1))
    return (center+err if upper else max(0, center-err))**k


def profile_caps():
    prefix = [0]
    for j in range(338):
        prefix.append(prefix[-1] + (math.gcd(210, j) == 1))
    return [max(prefix[s+b]-prefix[s] for s in range(210)) for b in range(129)]


CAP = profile_caps()


def wheel_method(par, e):
    ll, lr, tau, a, _, delta, eps, _, _ = par
    u, v, h = e.lo, e.hi, e.height
    U = (2*(1+eps)/tau-1)/3
    V = (1-U)/2
    curve = 9*(U-Q(1, 3))
    if not (0 < ll and 0 < tau and 0 < delta < 1 and 0 <= a
            and 0 <= u <= v and u <= U and HALF >= tau*v
            and 0 <= curve and u-V <= curve*u*u and 0 <= h):
        return "wheel_open"
    x = (HALF-tau*u)*lr
    y = (HALF-tau*v)*ll
    high = 1 <= 2*a+u
    price = (U-u)*tau*lr
    # exp(2)>4; the row guards make this a safe preliminary rejection.
    if high and 2 <= tau*a*ll and (x <= 2 or 4*(1-delta) < 3):
        if ((1-delta)*exp_bound(x, 20, True) <= 3
                and price <= (1-delta)*h*exp_bound(y, 20, False)):
            return "short6"
    if 3 > tau*a*ll or (x > 6 and 2*(1-delta) >= 1):
        return "wheel_open"
    lo = 2*(1-delta)*exp_bound(y, 16, False)
    hi = 2*(1-delta)*exp_bound(x, 16, True)
    b1 = math.ceil(hi)
    if b1 <= 128 and all(price*CAP[b] <= h*max(lo, b-1)
                         for b in range(math.ceil(lo), b1+1)):
        return "profile210" if high else "profile210_geometry"
    return "wheel_open"


def ball(x):
    return arb(fmpq(x.numerator, x.denominator))


def exp_integer(x, *, ceil):
    y = ball(x).exp()
    result = (y.ceil() if ceil else y.floor()).unique_fmpz()
    if result is None:
        raise ArithmeticError(f"ambiguous integer endpoint at {x}")
    return int(result)


def fixed_square_ratio(par, e):
    """Numerical ceiling from G25.FixedSquare.price with cell-specific amplitude.

    This optimistic reuse of the 1200/600 template still requires a legal cut
    and separate proofs of zero residual pairs before a passing price pays.
    """
    l, r, tau, _, _, d, eps, _, _ = par
    U = (2*(1+eps)/tau-1)/3
    V = (1-U)/2
    amp = U-V-min(U-V, e.lo-V, 9*(U-Q(1,3))*e.lo**2)
    assert 0 < e.height and 0 <= amp and HALF > tau*e.hi and 0 < d <= HALF
    width = 2 * ball((HALF-tau*e.hi)*l).exp()
    ratio = (ball(amp*tau*r/e.height)
             * (ball(Q(100,831)) + (720000/width)**2/ball(4*d*(1-d))))
    if not (ratio <= 1 or ratio > 1):
        raise ArithmeticError("ambiguous comparison at fixed square price")
    return ratio


def source_proof(i, j):
    if i == 19:
        if 21 <= j <= 36:
            return "square"
        if 846 <= j <= 883:
            return "short6"
        if 725 <= j <= 820 or 831 <= j <= 838:
            return "profile210"
    if i == 32:
        if 1241 <= j <= 1263:
            return "short6"
        if any(a <= j <= b for a, b in [(1167, 1197), (1201, 1204), (1206, 1212),
                                         (1219, 1223), (1231, 1234)]):
            return "profile210"
    return ""


def write_tsv(name, rows):
    with (HERE / name).open("w", encoding="utf-8", newline="") as out:
        writer = csv.DictWriter(out, rows[0], delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def main():
    ctx.prec = 256
    records, ranges = [], []
    for i, (par, recipes, cells) in reversed(list(enumerate(read_rows(), 1))):
        start = perf_counter()
        methods, counts = [], Counter()
        best_square = None
        best_square_j = None
        for j, cell in enumerate(cells):
            method = "square" if cell.recipe else wheel_method(par, cell)
            if cell.recipe:
                ratio = fixed_square_ratio(par, cell)
                counts["fixed_price"] += int(ratio <= 1)
                if best_square is None or ratio < best_square:
                    best_square, best_square_j = ratio, j
                elif not ratio >= best_square:
                    raise ArithmeticError(f"ambiguous fixed square minimum R{i} cell {j}")
            old = source_proof(i, j)
            if old and old != method:
                raise ValueError(f"G25 coverage disagreement at R{i} cell {j}: {old}/{method}")
            methods.append((method, bool(old)))
            counts[method] += 1
            counts["source_checked"] += int(bool(old))
        for (kind, old), run in groupby(enumerate(methods), key=lambda v: v[1]):
            indices = [j for j, _ in run]
            ranges.append(dict(row1=i, i=i-1, first_j=indices[0], last_j=indices[-1],
                               count=len(indices), branch=kind, proved_by_g25=int(old)))
        l, r, tau = par[:3]
        n_min = exp_integer(l/2, ceil=True)
        n_max = exp_integer(r/2, ceil=False)
        max_radius = max((rad for rad, _ in recipes), default=Q(0))
        # At the real upper endpoint, all integers d<R are among 1..ceil(R)-1.
        # This is the length of a naive flat d scan, before the support sieve.
        radius_scan = exp_integer(max_radius*tau*r, ceil=True)-1 if recipes else 0
        n_short = counts["short6"]
        n_prof = counts["profile210"] + counts["profile210_geometry"]
        records.append(dict(row1=i, i=i-1, lo=l, hi=r, cells=len(cells),
                            wheel=len(cells)-counts["square"], square=counts["square"],
                            radius_pairs=len(recipes), short6=n_short, profile210=n_prof,
                            profile210_needs_geometry=counts["profile210_geometry"],
                            wheel_open=counts["wheel_open"], g25_index_checked=counts["source_checked"],
                            fixed1200_price_fit=counts["fixed_price"], fixed1200_best_j=best_square_j,
                            fixed1200_best_ratio=best_square.str(12) if best_square is not None else "",
                            max_frozen_radius_scan=radius_scan, n_windows=n_max-n_min+1,
                            model_short6_s=round(n_short*27/61, 2),
                            model_profile210_s=round(n_prof*56/155, 2),
                            model_existing_abel_s=round(len(cells)*995/36301, 2),
                            model_open_wheel_s="NA" if counts["wheel_open"] else 0,
                            model_square_s="NA" if counts["square"] else 0,
                            python_scan_s=round(perf_counter()-start, 4)))
    assert sum(r["short6"] for r in records) == 1903
    assert sum(r["g25_index_checked"] for r in records) == 232
    assert sum(r["wheel"] for r in records) == 21795
    assert sum(r["square"] for r in records) == 14506
    write_tsv("cost_rows.tsv", records)
    write_tsv("cost_ranges.tsv", ranges)
    print(f"{len(records)} rows, {sum(r['cells'] for r in records)} cells, {len(ranges)} runs")


if __name__ == "__main__":
    main()
