"""Build H25 in dependency order, highest frozen row first, inside one compiler slot per module."""
import argparse
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from build_h25 import build


def ordered_modules(targets):
    sources = {p.stem: p for p in HERE.glob("*.lean")}
    ordered = []
    visited = set()
    visiting = set()

    def visit(name):
        if name in visited:
            return
        if name in visiting:
            raise ValueError(f"cyclic H25 import at {name}")
        visiting.add(name)
        for dep in re.findall(r"^import LegendreP2\.Proofs\.H25\.(\w+)",
                              sources[name].read_text("utf-8-sig"), re.M):
            visit(dep)
        visiting.remove(name)
        visited.add(name)
        ordered.append(name)

    if not targets:
        rows = sorted((n for n in sources if re.fullmatch(r"Row\d+",n)),
                      key=lambda n: int(n[3:]), reverse=True)
        targets = rows + sorted(n for n in sources if n not in rows and not n.endswith("Audit"))
        targets += [n for n in ("PaymentAudit","Audit") if n in sources]
    for name in targets:
        visit(name)
    return ordered


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("modules", nargs="*", help="target H25 module names, or all modules")
    cli.add_argument("--show", action="store_true", help="only display the build order")
    cli.add_argument("--direct", action="store_true", help="use the single-thread Lean driver under Lake")
    args = cli.parse_args()
    for module in ordered_modules(args.modules):
        if args.show:
            print(module)
        else:
            status = build(module, lake_build=False if args.direct else "single")
            if status:
                sys.exit(status)
