"""Package the frozen evidence and selected functions. The output needs only python-flint."""
import ast
import base64
import json
from pathlib import Path
import textwrap
import zlib
import argparse

HEADER='''"""Explicit Greaves sieve in a square window. Run with python -I -B -X utf8.
The embedded data are rational sieve choices, never computed margins.
--dump displays the choices. --rows writes an independent upper bound per q block.
"""
import argparse
import base64
import csv
import json
import math
import zlib
from math import isqrt
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as Q
from flint import arb, ctx, fmpq, fmpz
if not __debug__:
    raise RuntimeError("run without -O; the certificate checks its hypotheses with assertions")
ctx.prec = 160
_JQ, _jfmpq, _jfmpz, _jcache, _jmath = Q, fmpq, fmpz, lru_cache, math
'''
def extract(path,names):
    src=Path(path).read_text(encoding='utf-8-sig')
    lines=src.splitlines()
    blocks=[]
    for n in ast.parse(src).body:
        if isinstance(n,ast.FunctionDef):
            if n.name not in names and names!='*':
                continue
            start=min([n.lineno]+[d.lineno for d in n.decorator_list])-1
        elif isinstance(n,ast.Assign) and (names=='*' or any(isinstance(a,ast.Name) and a.id in names for a in n.targets)):
            start=n.lineno-1
        else:
            continue
        value='\n'.join(lines[start:n.end_lineno])
        value=value.replace('        from finite_s5 import gram_surplus\n','')
        blocks.append(value)
    return '\n\n'.join(blocks)

def build(out,recordlist):
    s=[HEADER]
    s.append(extract('finite_s5.py','*'))
    s.append(extract('main_s5.py',set("""
S5_END S5_GRID S5_SCALE S5_DEPTH S5_NUM S5_DEN S5_TAG DEGREE_SLACK GC
ball s5_tags s5_h s5_ceil s5_envelope rosser_factor mertens_pair _rosser lower
mesh log_ratio endpoint_error prime_integral cap_loss reciprocal_prime_factor
gram singleton weight_params s5_weight positive_s5
""".split())).replace('def ball(x):','S5_NUM, S5_DEN = 100027, 100000\n\ndef ball(x):'))
    s.append(extract('pair_s5.py',{'pair_cell','pair_kernel','pair_factor'}))
    s.append(extract('ledger_s5.py','*'))
    s.append(extract('engine_s5.py',{'small_caps','small_numerator','direct_square'}))
    s.append(extract('direct_rosser_s5.py',{'_dr_terms','direct_rosser_detail','direct_rosser_bound','direct_rosser_cell'}))
    s.append(extract('positive_bplus.py','*'))
    s.append(extract('positive_buchstab.py','*'))
    s.append(extract('replay_s5.py','*'))
    aux=extract('../S1_greaves_explicit/selberg_singleton.py',{'verify'})
    s.append(aux.replace('def verify():','def verify_gram_constants():').replace('    ctx.prec = 160\n',''))
    aux=extract('../R3_lower_n0/selberg_direct.py',{'constants'}).replace('F(','Q(')
    s.append(aux)
    data=json.loads(Path(recordlist).read_text(encoding='utf8'))
    for k,name in enumerate(data['designs']):
        data['designs'][k]=json.loads(Path(name).read_text(encoding='utf8'))
    encoded=base64.b85encode(zlib.compress(json.dumps(data,separators=(',',':')).encode(),9)).decode()
    s.append('PAYLOAD = (\n'+'\n'.join('    '+repr(encoded[i:i+96]) for i in range(0,len(encoded),96))+'\n)')
    s.append(Path('entry_s5.txt').read_text(encoding='utf-8-sig'))
    Path(out).write_text('\n\n\n'.join(s)+'\n',encoding='utf8')

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('recordlist');ap.add_argument('out',nargs='?',default='certificate_s5.py')
    args=ap.parse_args()
    build(args.out,args.recordlist)
