"""Explore lower trapezoid parameters with S8's negative ledger.

--explore trusts the preexisting S8 wheel tables and removes the positive
ledger entirely. Its output is only the grant required by the negative side.
Production replay independently verifies the tables and the actual grant.
"""
import argparse
import json
import sys
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path

from flint import arb

HERE = Path(__file__).resolve().parent
S8 = HERE.parent / "S8_close_seam"
sys.path.insert(0, str(S8))
import smooth_general as gen


def discovery_tables():
    from finite8_blocks import UniformDensity
    import finite8_square_tiers as tiers

    def table(file):
        return UniformDensity(json.loads((S8 / file).read_text(encoding="utf8")))

    gen.blocks = lru_cache(maxsize=1)(lambda: table("finite8_blocks.json"))
    gen.square_table = lru_cache(maxsize=1)(lambda: table("finite8_square_table.json"))
    tiers.load = lru_cache(maxsize=None)(lambda k: table(f"finite8_square_{k}.json"))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--explore", action="store_true")
    parser.add_argument("--discovery-tables", action="store_true")
    parser.add_argument("--slack", type=Q)
    parser.add_argument("--tag9", action="store_true")
    parser.add_argument("--support-only", action="store_true")
    parser.add_argument("--trial", action="append", required=True,
                        help="lo,hi,tau,a,b,delta,grid,fine,step")
    opts = parser.parse_args()
    if opts.explore or opts.discovery_tables:
        discovery_tables()
    if opts.slack is not None:
        assert 0 < opts.slack < Q(1,1000)
        gen.opt.s.DEGREE_SLACK = opts.slack
    if opts.explore:
        gen.positive_candidates = lambda *args: (arb(0), "discovery", "no-grant")
    elif opts.tag9:
        from tag9 import positive_candidates
        gen.positive_candidates = positive_candidates
    elif opts.support_only:
        from smooth_positive import candidates
        gen.positive_candidates = candidates
    for trial in opts.trial:
        lo, hi, tau, a, b, delta, grid, fine, step = map(Q, trial.split(","))
        if lo.denominator == 1:
            lo = int(lo)
        if hi.denominator == 1:
            hi = int(hi)
        net = gen.run(lo, hi, tau, a, b, delta, grid=int(grid), fine=int(fine), step=int(step))
        if opts.explore:
            print("DISCOVERY required grant", trial, (-net).str(14), flush=True)
        else:
            print("TABLE DISCOVERY" if opts.discovery_tables else "REPLAY full margin",
                  trial, net.str(17), flush=True)


if __name__ == "__main__":
    main()
