import re,sys,io
from fractions import Fraction as Q
from pathlib import Path
C=Path(r'D:\UGit\AI4S\legendre-almost-primes\release\certificates'); R=C/'rerun_2026-11-30'
def read(p):
    b=Path(p).read_bytes()
    if b[:2] in (b'\xff\xfe',b'\xfe\xff'): return b.decode('utf-16')
    if b'\x00' in b[:200]: return b.decode('utf-16-le',errors='replace')
    return b.decode('utf8')
BALL=r'\[(-?[0-9.]+(?:e[-+]?\d+)?) \+/- ([0-9.e+-]+)\]'
def lower(ball):
    m=re.fullmatch(BALL,ball)
    if not m:
        return Q(ball)
    return Q(m.group(1))-Q(m.group(2))
def parse(stage,text):
    out={}
    if stage=='S9':
        for m in re.finditer(r'^slab (\S+) (\S+) params .*? margin ('+BALL+')',text,re.M): out[(m.group(1),m.group(2))]=m.group(3)
    elif stage=='S8':
        for m in re.finditer(r'^VERIFIED S8 slab (\S+) (\S+) margin ('+BALL+')',text,re.M): out[(m.group(1),m.group(2))]=m.group(3)
    elif stage=='S7':
        for m in re.finditer(r'^slab (\S+) (\S+) design.*? margin ('+BALL+')',text,re.M): out[(m.group(1),m.group(2))]=m.group(3)
    elif stage=='S5':
        cur=None
        for line in text.splitlines():
            m=re.match(r'L (\S+) to (\S+) ',line)
            if m: cur=(m.group(1),m.group(2))
            m=re.match(r'net main .* margin ('+BALL+')',line)
            if m and cur: out[cur]=m.group(1); cur=None
    return out
jobs=[('S9',R/'S9_certificate.log',C/'S9_below_130'/'certificate_s9.log'),
      ('S8',R/'S8_certificate.log',C/'S8_close_seam'/'cert_s8.log'),
      ('S7',R/'S7_certificate.log',C/'S7_close_to_130'/'certificate_s7.log'),
      ('S5',R/'S5_certificate.log',C/'S5_greaves_end_to_end'/'certificate_s5.log')]
rows=[];summary=[]
for stage,new,old in jobs:
    if not new.exists(): continue
    a=parse(stage,read(new)); b=parse(stage,read(old))
    if stage=='S7':  # S7 log embeds S5 replay; keep extension slabs only
        pass
    npass=nfail=nsame=0; tight=None
    for k,v in a.items():
        lo=lower(v); ok=lo>0
        expected_neg = (stage=='S5' and k==('467','468'))
        status='PASS' if ok else ('NEGATIVE_AS_RECORDED(diagnostic slab, not part of cover)' if expected_neg else 'FAIL')
        if not expected_neg:
            npass+=ok; nfail+=(not ok)
            if tight is None or lo<tight[1]: tight=(k,lo,v)
        same = 'identical' if b.get(k)==v else ('MISSING_IN_RECORDED' if k not in b else 'DIFFERENT')
        nsame+= same=='identical'
        rows.append((stage,k[0],k[1],v,f'{float(lo):.15g}',status,b.get(k,''),same))
    missing=[k for k in b if k not in a]
    summary.append((stage,len(a),npass,nfail,nsame,tight,missing))
with open(R/'slab_results.tsv','w',encoding='utf8',newline='\n') as f:
    f.write('stage\tL_lo\tL_hi\tmargin_ball_rerun\tmargin_lower_bound\tstatus\tmargin_ball_recorded\trerun_vs_recorded\n')
    for r in rows: f.write('\t'.join(r)+'\n')
for s in summary: print(s)
