"""Inspect the actual embedded S8 Fourier source and its rational high-slab designs."""
import ast
import base64
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
import io
import json
from pathlib import Path, PurePosixPath
import sys
import zipfile
from flint import arb,ctx,fmpq

ROOT=Path(__file__).resolve().parent
D=Q(1,10**24)


def ball(x):
    t=Q(x)
    return arb(fmpq(t.numerator,t.denominator))


def audit(filename):
    data=filename.read_bytes()
    tree=ast.parse(data.decode('utf-8-sig'))
    archive_data=next(ast.literal_eval(i.value) for i in tree.body if isinstance(i,ast.Assign)
                      and any(isinstance(t,ast.Name) and t.id=='DATA' for t in i.targets))
    print('certificate SHA256',sha256(data).hexdigest())
    with zipfile.ZipFile(io.BytesIO(base64.b85decode(archive_data))) as z:
        names=z.namelist()
        assert len(names)==len(set(names))
        assert z.testzip() is None and all(not PurePosixPath(n).is_absolute() and '..' not in PurePosixPath(n).parts for n in names)
        def source(f):return z.read('S8_close_seam/'+f)
        plan=json.loads(source('cert_build_plan.json'))
        print('embedded components',plan['components'],'members',len(names))
        mods={PurePosixPath(n).name for n in names}
        needed=['cert_build_fourier.py','cert_build_window.py','cert_build_entry.py','smooth_general.py',
                'phase8_restricted.py','finite8_blocks.json','finite8_square_table.json','joint_signed.py',
                'finite_fourier.py','joint_mean.py','joint_lcm_moment.py','ledger_s5.py']
        assert set(needed)<=mods
        if b'finite8_square_tiers' in source('smooth_general.py'):
            tiers=ast.parse(source('finite8_square_tiers.py').decode('utf-8-sig'))
            tier_values=next(ast.literal_eval(i.value) for i in tiers.body if isinstance(i,ast.Assign)
                             and any(isinstance(t,ast.Name) and t.id=='TIERS' for t in i.targets))
            assert all('finite8_square_%d.json'%k in mods for k in tier_values)
            print('embedded dynamic square cutoffs',tier_values)
        for f in ['cert_build_fourier.py','cert_build_window.py','cert_build_entry.py','smooth_general.py',
                  'phase8_restricted.py','finite8_square_table.json','finite8_blocks.json']:
            code=source(f)
            local=(ROOT/f).read_bytes().removeprefix(bytes.fromhex('efbbbf'))
            print('embedded',f,sha256(code).hexdigest()[:16],'working copy identical',local==code)
        assert not any(b'\x00' in z.read(n) for n in names if n.endswith('.py'))
        for n in names:
            if n.startswith('S8_close_seam/') and n.endswith('.py'):
                for node in ast.walk(ast.parse(z.read(n).decode('utf-8-sig'))):
                    if isinstance(node,ast.Call) and isinstance(node.func,ast.Attribute) and node.func.attr=='with_name' and node.args:
                        a=node.args[0]
                        if isinstance(a,ast.Constant) and isinstance(a.value,str) and a.value.endswith('.json') and (ROOT/a.value).is_file():
                            assert a.value in mods,(n,a.value)
        grand=Counter()
        for row in plan['upper']:
            l,end=row['ends']
            tau,a,b,delta=map(Q,row['params'])
            assert 0<delta<=Q(1,2)
            u=Q(row['u'])/tau if row.get('u') is not None else (2*(1+D)/tau-1)/3
            assert tau*u<Q(1,2)
            saved=json.loads(source(row['witness']))
            ref_tau,_,ref_b,*_=map(Q,saved['exponents'])
            ref_u=Q(saved['rows'][-1][1])
            def shift(x):
                return b+(Q(x)-ref_b)*(u-b)/(ref_u-ref_b)
            current=b
            cnt=Counter()
            for i,j,item,lock in saved['rows']:
                t,t1=shift(i),shift(j)
                assert current==t<t1<=u
                current=t1
                method=lock['fourier']
                cnt[method]+=1
                if method=='Fourier-square':
                    assert len(lock['square'])==1
                    T=Q(lock['square'][0])
                    r=(T/tau-t1)/2
                    c=min(t,r,(1-t1)/2)
                    assert 0<c<=min(t,r) and r<=2*c and (r==c or c*tau*l>=7)
                    assert (1-max(tau*(t1+r),2*r*tau))*l>=1 and tau*t*l>=7
                elif method=='Fourier-Rosser':
                    assert len(lock['rosser'])==1
                    T=Q(lock['rosser'][0]); sig=T/tau-t1
                    assert tau*t*l>=7 and 1+max(tau*sig,tau*t1)*l<=l and ball(sig*tau*l)>arb(100000).log()
                    capmax=min(sig,max(a,min(t,(1-t1)/2)))
                    caps={capmax,min(capmax,max(a,Q('13.1')/(tau*l)))}
                    if item[0]=='free-Rosser': caps.add(min(capmax,Q(item[2])))
                    if item[0]=='finite-Rosser' and capmax>a and item[2][6:]:
                        caps.add(a+Q(item[2][6:])*(capmax-a))
                    valid=[c for c in caps if 0<c<=t and c<=capmax and 1<=sig/c<=16 and ball(c*tau*l)>arb(463181).log()]
                    assert valid and all(min(c,sig/3)<=a or 2*min(c,sig/3)+t1<=1 for c in valid)
                else:
                    assert method=='pointwise'
            assert current==u
            print('high slab',l,end,'locked candidate rows',dict(cnt))
            grand.update(cnt)
        print('total locked high candidate rows',dict(grand))


if __name__=='__main__':
    ctx.prec=144
    audit(Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'certificate_s8.py')
