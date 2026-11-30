"""Build the portable S8 verifier, preserving the directory layout of the S7 and S5 inputs."""
import argparse,base64,io,json,textwrap,zipfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
PARENT=HERE.parent
S7=PARENT/'S7_close_to_130'; S5=PARENT/'S5_greaves_end_to_end'
S5FILES='certificate_s5.py refinedC.json main_s5.py pair_s5.py finite_s5.py ledger_s5.py engine_s5.py direct_rosser_s5.py positive_bplus.py positive_buchstab.py'
S7FILES='certificate_s7.py extension_certificate.py extension_wheel.py extension_plan.json joint_signed.py joint_envelope.py joint_lcm_moment.py joint_mean.py finite_fourier.py finite_bounds.py finite_130.py finite_rosser.py finite_low_opt.py extension_large.py finite_low_smooth.py finite_low_weights.py finite_low_tag.py level_profile.py mixed_profile.py profile130.json'
S8FILES='cert_build_entry.py cert_build_window.py cert_build_fourier.py smooth_window.py smooth_general.py smooth_moment.py phase8_kernel.py phase8_moment.py finite8_blocks.py finite8_blocks.json cert_build_plan.json'
S8EXTRA='phase8_restricted.py finite8_square_table.py finite8_square_table.json finite8_fixed.py'
TEMPLATE='''"""Portable S8 Arb verifier. Dependencies: Python, numpy, python-flint.
Run default for the new slabs, --full-ray to replay the complete S7/S5 tail.
The compressed archive contains source and rational witness data. All margins are recomputed.
"""
import base64,io,pathlib,subprocess,sys,uuid,zipfile,shutil
from contextlib import contextmanager
@contextmanager
def extraction_directory():
    base=pathlib.Path.cwd().resolve()
    name='sieve_s8_'+uuid.uuid4().hex
    work=base/name
    work.mkdir()
    try: yield work
    finally:
        assert work.resolve()==base/name and work.parent==base
        shutil.rmtree(work)
DATA=(
{data}
)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Python assertions must be enabled')
    with extraction_directory() as td:
        work=pathlib.Path(td)
        with zipfile.ZipFile(io.BytesIO(base64.b85decode(DATA))) as ar:
            for entry in ar.namelist():
                p=pathlib.PurePosixPath(entry)
                assert not p.is_absolute() and '..' not in p.parts
            ar.extractall(work)
        target=work/'S8_close_seam'/'cert_build_entry.py'
        runner="import pathlib,runpy,sys; p=pathlib.Path(sys.argv.pop(1)); sys.path.insert(0,str(p.parent)); sys.argv[0]=str(p); runpy.run_path(str(p),run_name='__main__')"
        subprocess.run([sys.executable,'-I','-B','-X','utf8','-c',runner,str(target),*sys.argv[1:]],check=True)
'''
def pack():
    plan=json.loads((HERE/'cert_build_plan.json').read_text(encoding='utf-8-sig'))
    names=set(S8FILES.split())|{r['witness'] for r in plan['upper']}|{n for n in S8EXTRA.split() if (HERE/n).exists()}
    names.update(f.name for f in HERE.glob('finite8_square_*.json'))
    # Catch additional task-local runtime dependencies named in finalized smooth_general.
    import ast
    todo=list(names)
    while todo:
        name=todo.pop()
        if not name.endswith('.py'):continue
        for node in ast.walk(ast.parse((HERE/name).read_text(encoding='utf-8-sig'))):
            mods=[node.module] if isinstance(node,ast.ImportFrom) else [m.name for m in node.names] if isinstance(node,ast.Import) else []
            for mod in mods:
                aux=f'{mod}.py'
                if mod and aux not in names and (HERE/aux).is_file():
                    names.add(aux);todo.append(aux)
    buf=io.BytesIO()
    with zipfile.ZipFile(buf,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for folder,files in ((S5,S5FILES.split()),(S7,S7FILES.split()),(HERE,sorted(names))):
            for f in files:
                val=(folder/f).read_bytes()
                if val.startswith(b'\xef\xbb\xbf'):val=val[3:]
                zi=zipfile.ZipInfo(f'{folder.name}/{f}',(2026,1,1,0,0,0))
                z.writestr(zi,val,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
    data=base64.b85encode(buf.getvalue()).decode('ascii')
    txt=TEMPLATE.format(data='\n'.join('    b'+repr(data[i:i+96]) for i in range(0,len(data),96)))
    (HERE/'certificate_s8.py').write_text(txt,encoding='utf8')
    print('portable S8 certificate',len(txt),'bytes')
if __name__=='__main__':pack()

