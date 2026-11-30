"""Verify closed S8 slabs and their connection to the S7 and S5 ray."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
from fractions import Fraction as Q
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
S7 = HERE.parent / 'S7_close_to_130'


def covered(records):
    merged = []
    for lo, hi in sorted(tuple(r['ends']) for _, r in records):
        if merged and lo <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(hi, merged[-1][1]))
        else:
            merged.append((lo, hi))
    return merged


def replay(records):
    import cert_build_window as upper
    from smooth_general import run
    from shape_s8 import multiplier
    upper.s.verify_gram_constants()
    upper.s.constants(upper.s.ctx.prec)
    density = None
    if any(record.get('block') for _, record in records):
        from finite8_blocks import verify, UniformDensity
        rows = json.loads((HERE / 'finite8_blocks.json').read_text())
        verify(rows)
        density = UniformDensity(rows)
    for name, record in records:
        lo, hi = record['ends']
        assert 130 <= lo < hi <= 339
        tau, a, b, delta = map(Q, record['params'])
        scale = Q(record.get('scale', 1))
        with (multiplier(scale) if scale != 1 else nullcontext()):
            if name == 'low':
                value = run(lo, hi, tau, a, b, delta, **record['options'])
            else:
                witness = json.loads((HERE / record['witness']).read_text())
                supplied = None
                if record.get('mix'):
                    supplied = run(lo, hi, tau, a, b, delta, retain=True, **record['mix'])
                value = upper.outer(witness, lo, hi, delta, (tau, a, b),
                                    record.get('full', False), density if record.get('block') else None,
                                    supplied, wide_pairs=record.get('wide_pairs', False),
                                    vector=record.get('vector', False), scale=scale)
        assert value > 0, (record, value)
        print('VERIFIED S8 slab', lo, hi, 'margin', value.str(20), flush=True)


def main():
    if not __debug__:
        raise RuntimeError('Python assertions must be enabled')
    p = argparse.ArgumentParser()
    p.add_argument('--full-ray', action='store_true')
    p.add_argument('--only', choices=('low', 'upper'))
    p.add_argument('--slab', type=int, nargs=2)
    p.add_argument('--jobs', type=int, default=4)
    p.add_argument('--worker', type=int, help=argparse.SUPPRESS)
    args = p.parse_args()
    assert args.jobs > 0
    plan = json.loads((HERE / 'cert_build_plan.json').read_text())
    records = [(n, row) for n in ('low', 'upper') for row in plan[n]
               if (not args.only or n == args.only) and (not args.slab or row['ends'] == args.slab)]
    assert records, 'requested slab is absent from the frozen proof'
    jobs = min(args.jobs, len(records))
    if args.worker is not None:
        assert 0 <= args.worker < jobs
        replay(records[args.worker::jobs])
        return
    if jobs == 1:
        replay(records)
    else:
        bootstrap = "import pathlib,runpy,sys; p=pathlib.Path(sys.argv.pop(1)); sys.path.insert(0,str(p.parent)); sys.argv[0]=str(p); runpy.run_path(str(p),run_name='__main__')"
        cmd = [sys.executable,'-I','-B','-X','utf8','-c',bootstrap,str(Path(__file__).resolve()),'--jobs',str(jobs)]
        if args.only:
            cmd.extend(('--only', args.only))
        if args.slab:
            cmd.extend(('--slab', *map(str, args.slab)))
        def verify_batch(i):
            subprocess.run([*cmd, '--worker', str(i)], check=True)
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            list(pool.map(verify_batch, range(jobs)))
    if args.full_ray:
        subprocess.run([sys.executable,'-B','-X','utf8',str(S7/'certificate_s7.py')],check=True,cwd=S7)
    if args.only or args.slab:
        return
    merged = covered(records)
    assert merged[-1][1] == 339 and merged == list(map(tuple, plan['components']))
    for lo,hi in merged[:-1]:
        print('VERIFIED S8 finite component', lo, hi)
    print('VERIFIED S8 ray L >=',merged[-1][0], 'using S7 seam 339 and S5 seam 468')
    if args.full_ray:
        print('S7 and S5 tails independently replayed')


if __name__ == '__main__':
    main()
