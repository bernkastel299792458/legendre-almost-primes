"""Extract exact source signatures of the public theorem roots audited by verify_h25."""
import argparse
import os
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0,str(ROOT))
from verify_h25 import public_roots


def mask_noncode(src):
    """Keep character offsets and line endings, hiding strings and nested comments."""
    out = list(src)
    i, depth = 0,0
    string = False
    while i<len(src):
        start=i
        if depth:
            if src.startswith("/-",i):
                depth+=1
                i+=2
            elif src.startswith("-/",i):
                depth-=1
                i+=2
            else:
                i+=1
        elif string:
            if src[i]=="\\":
                i=min(len(src),i+2)
            else:
                string=src[i]!='"'
                i+=1
        elif src.startswith("/-",i):
            depth=1
            i+=2
        elif src.startswith("--",i):
            newline=src.find("\n",i)
            i=newline if newline>=0 else len(src)
        elif src[i]=='"':
            string=True
            i+=1
        else:
            i+=1
            continue
        for j in range(start,i):
            if out[j]!="\n":
                out[j]=" "
    if depth or string:
        raise ValueError("unterminated comment or string")
    return "".join(out)


TOKEN=re.compile(r":=|[()\[\]{}⦃⦄⟨⟩]|[\w'!?]+")
PARENS=dict(zip("([{⦃⟨",")]}⦄⟩"))


def signature_end(code,start,stop):
    stack=[]
    let_assignments=0
    for match in TOKEN.finditer(code,start,stop):
        token=match[0]
        if token in PARENS:
            stack.append(PARENS[token])
        elif token in PARENS.values():
            if not stack or stack.pop()!=token:
                raise ValueError(f"unbalanced signature at offset {match.start()}")
        elif not stack:
            if token in ("let","letI","let_fun","have","haveI"):
                let_assignments+=1
            elif token==":=":
                if not let_assignments:
                    return match.start()
                let_assignments-=1
    raise ValueError(f"no top-level proof assignment at offset {start}")


EVENT=re.compile(r"^(?:namespace[ \t]+(?P<namespace>[\w.]+)|"
                 r"(?:noncomputable[ \t]+)?(?P<section>section)(?:[ \t]+[\w.]+)?|"
                 r"(?P<end>end)(?:[ \t]+[\w.]+)?|"
                 r"theorem[ \t]+(?P<theorem>[\w.]+))(?=[ \t\n:(\[{]|$)",re.M)


def extract(path):
    source=path.read_text("utf-8-sig")
    code=mask_noncode(source)
    scopes=[]
    results=[]
    events=list(EVENT.finditer(code))
    for pos,event in enumerate(events):
        if event["namespace"]:
            scopes.append(event["namespace"])
        elif event["section"]:
            scopes.append(None)
        elif event["end"]:
            if not scopes:
                raise ValueError(f"unmatched end in {path.name}")
            scopes.pop()
        else:
            name=event["theorem"]
            namespace=".".join(s for s in scopes if s)
            start=event.start()
            stop=events[pos+1].start() if pos+1<len(events) else len(code)
            end=signature_end(code,event.end(),stop)
            line=1+code.count("\n",0,start)
            results.append((namespace,name,line,source[start:end].rstrip()))
    return results


def render(directory=HERE):
    _,expected=public_roots()
    found={}
    contents=[]
    for src in sorted(HERE.glob("*.lean")):
        if src.stem in ("Audit","PaymentAudit"):
            continue
        relative=Path(os.path.relpath(src,directory)).as_posix()
        for ns,name,line,signature in extract(src):
            fullname=ns+"."+name
            if fullname in found:
                raise ValueError(f"duplicate theorem {fullname}")
            found[fullname]=src.stem
            contents.extend((f"### `{fullname}`","",
                             f"命名空间 `{ns}`。[{src.name} 第 {line} 行]({relative}#L{line})","",
                             "```lean",signature,"```",""))
    if found!=expected:
        bad=sorted(k for k in found.keys()|expected.keys() if found.get(k)!=expected.get(k))
        raise ValueError(f"declaration set differs from verify_h25.public_roots: {bad}")
    return "\n".join(("# H25 公开定理签名","",
                      f"以下 {len(found)} 个声明与 `verify_h25.public_roots()` 的名称和模块逐项一致。类型保留源文件使用的记号及命名空间。",
                      "",*contents))


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check",action="store_true")
    cli.add_argument("--output",type=Path,default=HERE/"SIGNATURES.md")
    args=cli.parse_args()
    doc=render(args.output.resolve().parent)
    if args.check:
        if args.output.read_text("utf-8")!=doc:
            raise SystemExit(f"stale signatures in {args.output}")
    else:
        args.output.write_text(doc,encoding="utf-8",newline="\n")
    print(f"{doc.count('### ')} theorem signatures matched; {args.output}")
