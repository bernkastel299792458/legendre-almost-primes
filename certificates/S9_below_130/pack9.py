"""Build the single-file replay from the actual S8 archive and S9 text sources."""
import ast
import base64
import hashlib
import io
from pathlib import Path
import zipfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parent/'S8_close_seam'/'certificate_s8.py'
TEMPLATE = '''"""S9 portable checker. Run with Python, numpy and python-flint.
--plan shows the exact parameters; --slab LO HI verifies a selected closed slab.
Default verifies the new finite interval and its two seams.
"""
import base64, io, pathlib, subprocess, sys, shutil, uuid, zipfile

DATA = (
{data}
)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    base = pathlib.Path.cwd().resolve()
    name = 'sieve_s9_' + uuid.uuid4().hex
    work = base/name
    work.mkdir()
    try:
        with zipfile.ZipFile(io.BytesIO(base64.b85decode(DATA))) as ar:
            for entry_name in ar.namelist():
                p = pathlib.PurePosixPath(entry_name)
                assert not p.is_absolute() and '..' not in p.parts and ':' not in entry_name and chr(92) not in entry_name
            ar.extractall(work)
        script = work/'S9_below_130'/'s9_replay.py'
        bootstrap = "import pathlib,runpy,sys; p=pathlib.Path(sys.argv.pop(1)); sys.path.insert(0,str(p.parent)); sys.argv[0]=str(p); runpy.run_path(str(p),run_name='__main__')"
        subprocess.run([sys.executable,'-I','-B','-X','utf8','-c',bootstrap,str(script),*sys.argv[1:]],check=True)
    finally:
        assert work.resolve()==base/name and work.parent==base
        shutil.rmtree(work)
'''


def pack():
    source = BASE.read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    print('S8 input file SHA-256',digest)
    assert digest == 'ab99374822be24aa6d96c8cfd6fb2090fe253f52ed22f745a98ee05e4b5dc074'
    assignment, = [n for n in ast.parse(source).body if isinstance(n,ast.Assign)
                   and n.targets[0].id=='DATA']
    archive = io.BytesIO(base64.b85decode(ast.literal_eval(assignment.value)))
    with zipfile.ZipFile(archive,'a',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for filename in ('s9_replay.py','slabs9.json','tag9.py','prefix9.py','short9.py','audit9_square.py'):
            entry = zipfile.ZipInfo('S9_below_130/'+filename,(2026,1,1,0,0,0))
            z.writestr(entry,(HERE/filename).read_bytes(),zipfile.ZIP_DEFLATED,9)
    data = base64.b85encode(archive.getvalue()).decode('ascii')
    literal = '\n'.join('    b'+repr(data[i:i+96]) for i in range(0,len(data),96))
    target = HERE/'certificate_s9.py'
    target.write_bytes(TEMPLATE.format(data=literal).encode('utf8'))
    print('S9 output file SHA-256',hashlib.sha256(target.read_bytes()).hexdigest())


if __name__ == '__main__':
    pack()
