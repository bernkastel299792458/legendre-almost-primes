"""Reprice fixed integer Selberg squares at several small prime cutoffs."""
from functools import lru_cache
from pathlib import Path
import json
from fractions import Fraction as Q
from finite8_square_table import DEFAULT, cap, verify

HERE=Path(__file__).resolve().parent
TIERS=(61,83,109,139,181,251,383,613)


def filename(smooth):
    return HERE/('finite8_square_%d.json'%smooth)


def generate(smooth):
    data=json.loads(DEFAULT.read_text(encoding='utf8'))
    # A uniform 2%-mesh held fixed, through 10^8.8; costs saturate for
    # the small prime caps well before the unrestricted radii do.
    subset=data[::3]
    out=[]
    for B,old,r in subset:
        if B>600000000: break
        out.append((B,cap(B,r,smooth),r))
    assert len(out)>700
    filename(smooth).write_text(json.dumps(out,separators=(',',':')),encoding='utf8')


@lru_cache(maxsize=None)
def load(smooth):
    table=json.loads(filename(smooth).read_text(encoding='utf8'))
    return verify(table,smooth)


def select(smooth):
    return max((s for s in TIERS if s<=smooth),default=0)


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('--generate',action='store_true')
    p.add_argument('--tiers',nargs='+',type=int,default=TIERS)
    args=p.parse_args()
    for s in args.tiers:
        if args.generate: generate(s)
        f=load(s)
        print('prime cutoff',s,'bounds H>=10^4/10^5/10^6/10^7/10^8',
              *[round(float(f(Q(10**k))),7) for k in range(4,9)],flush=True)
