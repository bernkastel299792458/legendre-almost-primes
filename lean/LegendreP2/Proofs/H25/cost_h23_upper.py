"""Floating feasibility test for H23 interval-upper recurrence on square cells.

Fix a prefix of primes below T <= min(q,sqrt(D/q)). At v with no selected
prime below T the exterior charge is at most C_q. Otherwise any nonzero
marked event must come from a p|v with z<=p<T and v/p sifted to q. Bound
the first term with H23's upper entry at q, and each marked term with the
upper entry at pq using the largest H23 prefix below the lower bound on q.
Minimize over all 6,543 possible root prefixes allowed by T. This is only a
parameter search; it produces no Lean or numerical certificate.
"""
import argparse
import math
import sys

import numpy as np

from cost_rows import HERE, read_rows

sys.path.insert(0, str(HERE.parents[4] / "H23_cells"))
import generate_cells as h23


def upper_table(ticks):
    if ticks == 1:
        return np.array([h for _, h in h23.dp()], dtype=float)/h23.SCALE
    grid = np.arange(84*ticks+1)/ticks
    rho = 32*2.**(-grid)
    err = 1+np.floor(h23.SCALE*np.minimum(rho, rho*rho)).astype(np.int64)
    low = np.maximum(0, h23.SCALE-err)
    tab = np.empty((len(h23.PRIMES)+1,len(grid)), dtype=np.int64)
    tab[0] = h23.SCALE+err
    for i,p in enumerate(h23.PRIMES):
        s = math.ceil(ticks*math.log2(p))
        upper = tab[i]
        tab[i+1,:s] = upper[:s]
        tab[i+1,s:] = upper[s:]-low[:-s]//p
        low[s:] = np.maximum(0, low[s:]-(upper[:-s]//p+1))
        low[:s] = 0
    return tab/h23.SCALE


def experiment(row, parts, ticks):
    par, _, cells = row
    ll, rr, tau, a, _, delta, eps, _, _ = map(float, par)
    assert delta >= 1/5
    U = (2*(1+eps)/tau-1)/3
    V = (1-U)/2
    W = U-V
    dp = upper_table(ticks)
    primes = np.array(h23.PRIMES)
    logs = np.log(primes)
    log2p = np.log2(primes)
    selected = [(j, c) for j, c in enumerate(cells) if c.recipe]
    worst = np.zeros(len(selected))

    def weight(t):
        return np.minimum(np.minimum(W, t-V), 9*(U-1/3)*t*t)

    for s in range(parts):
        l = ll+(rr-ll)*s/parts
        r = ll+(rr-ll)*(s+1)/parts
        pair_weight = np.where(primes < math.exp(tau*a*l), 0,
                               np.maximum(0, weight(logs/(tau*l)))/primes)
        for i, (_, c) in enumerate(selected):
            u, v = float(c.lo), float(c.hi)
            kreal = math.log2(64*(1-delta)) + (0.5-tau*v)*l/math.log(2)
            k = min(84*ticks, math.floor(kreal*ticks))
            qmin = math.exp(tau*u*l)
            root_end = np.searchsorted(primes, math.exp(tau*l*min(u, (1-v)/2)))
            pair_end = np.searchsorted(primes, qmin)
            kchild = np.minimum(84*ticks, np.floor(ticks*(kreal-log2p[:root_end])).astype(int))
            valid = kchild >= 0
            if not valid.all():
                # Only the root prefixes whose children have a valid capacity.
                root_end = int(np.argmax(~valid))
                kchild = kchild[:root_end]
            if k < 0:
                worst[i] = math.inf
                continue
            pair = np.r_[0, np.cumsum(dp[pair_end, kchild]*pair_weight[:root_end])]
            prices = ((W-weight(u))*dp[:root_end+1, k]+pair)*r*tau
            worst[i] = max(worst[i], prices.min()/float(c.height))
    best = int(worst.argmin())
    return (len(worst), int(sum(worst <= 1)), selected[best][0], worst[best], worst[0])


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--row", type=int, choices=range(17,39), default=38)
    cli.add_argument("--parts", type=int, nargs="+", default=[1,8])
    cli.add_argument("--ticks", type=int, nargs="+", choices=[1,2,4,8,16], default=[1])
    args = cli.parse_args()
    row = read_rows()[args.row-1]
    print("row1\tparts\tticks_per_bit\tsquare\tfit\tbest_j\tbest_ratio\tfirst_square_ratio")
    for ticks in args.ticks:
        for parts in args.parts:
            if parts < 1:
                cli.error("--parts must be positive")
            print(args.row, parts, ticks, *experiment(row, parts, ticks), sep="\t", flush=True)
