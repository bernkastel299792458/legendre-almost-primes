"""Verify the entire ray in two independent Python processes, including S5's tail."""
import json
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
S5 = HERE.parent / 'S5_greaves_end_to_end'


def check(path, *args):
    # Do not let a patch of S5's functions used by the extension affect the tail.
    cmd = [sys.executable, '-B', '-X', 'utf8', str(path), *map(str,args)]
    output = []
    with subprocess.Popen(cmd, cwd=HERE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, encoding='utf8') as child:
        for line in child.stdout:
            output.append(line)
            print(line, end='', flush=True)
        if child.wait():
            raise RuntimeError(f'{path.name} failed its replay')
    return ''.join(output)


def main():
    if not __debug__:
        raise RuntimeError('enable Python assertions for the certificate')
    plan_path = HERE/'extension_plan.json'
    plan = json.loads(plan_path.read_text(encoding='utf8'))
    assert plan['slabs'][0][0] == plan['start'] and plan['slabs'][-1][1] == 468
    tail = check(S5/'certificate_s5.py')
    assert 'VERIFIED full ray L >= 468' in tail
    extension = check(HERE/'extension_certificate.py', '--verify', plan_path)
    assert json.loads(plan_path.read_text(encoding='utf8')) == plan
    assert f"VERIFIED extension to S5 ray, L >= {plan['start']}" in extension
    print(f"VERIFIED complete S7 ray L >= {plan['start']} with seam 468")


if __name__=='__main__':
    main()
