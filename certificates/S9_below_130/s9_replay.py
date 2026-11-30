"""Check every S9 slab from rational parameters and the frozen S8 sources."""
import argparse
import json
import sys
from fractions import Fraction as Q
from pathlib import Path

from flint import arb, ctx

HERE = Path(__file__).resolve().parent
S8 = HERE.parent/'S8_close_seam'
sys.path.insert(0,str(S8))


def replay():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = argparse.ArgumentParser()
    parser.add_argument('--slab', type=Q, nargs=2, action='append')
    parser.add_argument('--plan', action='store_true')
    parser.add_argument('--full-ray', action='store_true',
                        help='Additionally rerun S8, S7 and S5 through infinity')
    args = parser.parse_args()
    assert not (args.slab and args.full_ray)
    plan = json.loads((HERE/'slabs9.json').read_text(encoding='utf8'))
    if args.plan:
        print(json.dumps(plan,ensure_ascii=False,indent=2))
        return
    ctx.prec = 144
    import cert_build_window as ref
    import smooth_general as gen
    import tag9
    import short9
    import audit9_square
    native = gen.positive_candidates
    original_wheel,original_square = gen.wheel_density,gen.bad_square
    audit9_square.install(gen)
    strengthened_square = gen.bad_square
    ref.s.verify_gram_constants()
    ref.s.constants(ctx.prec)
    rows = plan['rows']
    bounds = [tuple(map(Q,row[:2])) for row in rows]
    assert bounds[0][0] == Q(plan['threshold']) and bounds[-1][1] == 130
    assert all(l < h for l,h in bounds)
    assert all(l == h for (_,h),(l,_) in zip(bounds,bounds[1:]))
    if args.slab:
        assert all(tuple(interval) in bounds for interval in args.slab)
    used = 0
    lowest = None
    for row,(l,h) in zip(rows,bounds):
        if args.slab and [l,h] not in args.slab:
            continue
        _,_,family,tau,a,b,delta,grid,fine,step,slack = row
        tau,a,b,delta,slack = map(Q,(tau,a,b,delta,slack))
        gen.opt.s.DEGREE_SLACK = slack
        assert family in ('S8','finite','small')
        gen.positive_candidates = native if family=='S8' else tag9.positive_candidates
        gen.bad_square = strengthened_square if family=='small' else original_square
        gen.wheel_density = short9.adaptive_wheel if family=='small' else original_wheel
        z = gen.ball(a*tau*l).exp()
        Z = gen.ball(b*tau*l).exp()
        assert l>6 and z > 3 and gen.ball(a*tau*h).exp() < 2_000_000
        if family != 'small':
            assert gen.wheel.smooth_limit(gen.ball(a*tau*l),gen.wheel.MAX_K) >= 61
        if family == 'S8':
            assert Z > 463181 and l.denominator == h.denominator == 1
        assert (2*gen.ball(-l/2).exp() < gen.ball(slack*l) and
                0 < delta <= Q(1,2) and tau*gen.opt.weight_params(tau)[0] < Q(1,2))
        print('DOMAIN',l,h,'family',family,'z_left',z.str(13),'Zb_left',Z.str(13),
              'degree_slack',slack,flush=True)
        left = int(l) if l.denominator==1 else l
        right = int(h) if h.denominator==1 else h
        value = gen.run(left,right,tau,a,b,delta,grid=grid,step=step,fine=fine)
        assert value > 0, (row,value)
        n = int((value.lower()*10**12).floor().unique_fmpz())
        assert value > gen.ball(Q(n,10**12))
        lowest = n if lowest is None else min(lowest,n)
        print('VERIFIED slab',l,h,'margin >',f'{n//10**12}.{n%10**12:012d}',flush=True)
        used += 1
    if args.slab:
        assert used == len({tuple(i) for i in args.slab})
        return
    assert used == len(rows)
    n3 = 32*10**23
    L0 = Q(plan['threshold'])
    n0 = gen.ball(L0/2).exp().ceil().unique_fmpz()
    assert n0 is not None and n0 <= n3+1
    print('VERIFIED contiguous S9 closed slabs',used,'from',L0,'to',130,
          'min margin >',f'{lowest//10**12}.{lowest%10**12:012d}')
    print('VERIFIED n0 =',n0,'N3 endpoint',n3,'2 log(N3)',(2*arb(n3).log()).str(28))
    print('VERIFIED k=0 suffices using N3 prefix and S8 ray')
    from prefix9 import run as check_prefix
    prefix = check_prefix()
    assert n0<=prefix+1
    print('VERIFIED all integer n >= 1 using elementary prefix, S9 slabs and the S8 ray')
    if args.full_ray:
        import subprocess
        subprocess.run([sys.executable,'-B','-X','utf8',str(S8/'cert_build_entry.py'),
                        '--jobs','2','--full-ray'],check=True,cwd=S8)


if __name__ == '__main__':
    replay()
