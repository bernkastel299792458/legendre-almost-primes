"""Combine each row's disjoint G25/H25 packets with successful Lean build logs.

The elapsed seconds are measured whole-module wall time, including imports.
Only cached modules at least as recent as their sources count as checked.
Totals describe index-specific singleton theorems. They do not turn a
partially checked row into a complete L9 proof.
"""
from collections import defaultdict

from cost_jobs import HERE, read_tsv
from cost_rows import write_tsv


STAGES = ["replay_unsplit","replay_subdivisions","replay_2310","replay_fixed_square",
          "replay_prefix_wheel","replay_prefix_square",
          "replay_prefix_slab_wheel","replay_prefix_slab_square","replay_refined_2310"]


def main():
    root = HERE.parents[3]
    timings = root/"logs/timings.tsv"
    cache = root/"lean/.lake/build/lib/lean/LegendreP2/Proofs/H25"
    elapsed = {}
    if timings.exists():
        for line in timings.read_text("utf-8").splitlines():
            module, sec, code, log = line.split("\t")
            if code == "0" and module not in elapsed:
                source = HERE/f"{module}.lean"
                result = cache/f"{module}.olean"
                recorded_start = int(log.removesuffix(".log").rsplit("_",1)[1])
                if (source.is_file() and result.is_file()
                        and source.stat().st_mtime_ns <= min(recorded_start,result.stat().st_mtime_ns)):
                    elapsed[module] = (float(sec),log)
    packets = defaultdict(list)
    for rec in read_tsv(HERE/"cost_jobs.tsv"):
        packets[int(rec["row1"])].append(rec)
    output = []
    for i, rs in sorted(packets.items(),reverse=True):
        total = sum(int(r["count"]) for r in rs)
        old = sum(int(r["count"]) for r in rs if r["stage"]=="reuse")
        row = dict(row1=i,lo=rs[0]["lo"],hi=rs[0]["hi"],cells=total,g25_index_checked=old)
        proved = old
        modules = set()
        combined = f"Row{i}"
        slab_module = f"PrefixSlabRow{i}"
        for stage in STAGES:
            part = [r for r in rs if r["stage"]==stage]
            success = [r for r in part if r["module"] in elapsed]
            assert len(part)<=1
            paid = sum(int(r["count"]) for r in success)
            row[stage+"_checked"] = paid
            cost = sum(elapsed[r["module"]][0] for r in success)
            single = success and success[0]["module"] not in {combined,slab_module}
            row[stage+"_wall_s"] = round(cost,3) if single else ""
            proved += paid
            modules.update(r["module"] for r in success)
        seconds = sum(elapsed[name][0] for name in modules)
        conditional = i==38 and "LPWidthsRow38" in elapsed
        lp_cells = len({r["j"] for r in read_tsv(HERE/"cost_lp_domains.tsv")}) if conditional else 0
        row.update(index_proved=proved,index_remaining=total-proved,
                   combined_module_wall_s=elapsed[combined][0] if combined in modules else "",
                   prefix_slab_module_wall_s=elapsed[slab_module][0] if slab_module in modules else "",
                   conditional_lp_budget_cells=lp_cells,
                   conditional_lp_wall_s=elapsed["LPWidthsRow38"][0] if conditional else "",
                   h25_row_modules_wall_s=round(seconds,3))
        output.append(row)
    write_tsv("cost_builds.tsv",output)
    print(f"{sum(r['index_proved'] for r in output)} indexed proofs in rows 38..17")


if __name__=="__main__":
    main()
