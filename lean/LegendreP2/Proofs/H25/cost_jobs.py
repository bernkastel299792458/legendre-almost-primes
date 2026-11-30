"""Disjoint row/cell ownership for L>=40. Work package names are module basenames.

Registered H25 witnesses are replay tasks even if the local build is pending.
The full union, including reusable G25 work, is verified against packedRow.
Both endpoint and price data for any proposed witness are checked in Lean.
"""
import csv
from collections import defaultdict
from itertools import groupby

from cost_rows import HERE, read_rows, source_proof, write_tsv


def compress(indices):
    pieces = []
    for _, group in groupby(enumerate(indices), lambda item: item[1]-item[0]):
        run = [j for _, j in group]
        pieces.append(str(run[0]) if len(run)==1 else f"{run[0]}..{run[-1]}")
    return ",".join(pieces)


def read_tsv(path):
    with path.open("rb") as stream:
        encoding = "utf-16" if stream.read(2) in (b"\xff\xfe", b"\xfe\xff") else "utf-8-sig"
    with path.open(encoding=encoding) as source:
        return list(csv.DictReader(source, delimiter="\t"))


def main():
    rows = read_rows()
    runs = read_tsv(HERE/"cost_ranges.tsv")
    manifest = HERE/"payment_trees.tsv"
    trees = {(int(d["row1"]), int(d["cell0"])) for d in read_tsv(manifest)}
    large = {(int(d["row"]), int(d["j"])) for d in read_tsv(HERE/"large_wheel_indices.tsv")}
    fixed = {(int(d["row"]), int(j)) for d in read_tsv(HERE/"wheel_square_scan.tsv")
             for j in d["indices"].split(",") if j}
    prefix = {(int(d["row"]), int(d["j"])):d["branch"] for d in read_tsv(HERE/"prefix_indices.tsv")}
    slab = {(int(d["row"]), int(d["j"])):d["branch"] for d in read_tsv(HERE/"prefix_slab_indices.tsv")}
    refined={int(d["j"]) for d in read_tsv(HERE/"refined_2310.tsv") if d["result"]=="certified_subdivision"}
    lp_file=HERE/"cost_lp_domains.tsv"
    lp={int(d["j"]) for d in read_tsv(lp_file)} if lp_file.exists() else set()
    assert not (large & trees) and not (set(prefix) & (fixed|trees|large))
    assert not (set(slab) & (fixed|trees|large|set(prefix)))
    tasks = []
    for row in range(38,16,-1):
        par, _, cells = rows[row-1]
        groups = defaultdict(list)
        coverage = set()
        for run in runs:
            if int(run["row1"]) != row:
                continue
            for j in range(int(run["first_j"]),int(run["last_j"])+1):
                if j in coverage:
                    raise ValueError(f"duplicate R{row} j{j}")
                coverage.add(j)
                br = run["branch"]
                g25 = source_proof(row,j)
                if g25:
                    module = dict(short6="G25.PriorityCells",profile210="G25.PriorityProfile",
                                  square="G25.FixedSquare")[g25]
                    stage = "reuse"
                elif (row,j) in trees:
                    assert br == "wheel_open"
                    module = f"PaymentRow{row}" if row>=32 else f"Row{row}"
                    stage = "replay_subdivisions"
                elif (row,j) in large:
                    assert br == "wheel_open"
                    module,stage = f"Row{row}", "replay_2310"
                elif (row,j) in fixed:
                    assert br == "square"
                    module,stage = f"WheelSquareRow{row}", "replay_fixed_square"
                elif br in ("short6", "profile210"):
                    module = f"WheelRow{row}" if row>=33 else f"Row{row}"
                    stage = "replay_unsplit"
                elif (row,j) in prefix:
                    assert prefix[row,j] == ("square" if br=="square" else "wheel")
                    module,stage = f"Row{row}", "replay_prefix_"+prefix[row,j]
                elif (row,j) in slab:
                    assert slab[row,j] == ("square" if br=="square" else "wheel")
                    module = f"PrefixSlabRow{row}" if row>=36 else f"Row{row}"
                    stage = "replay_prefix_slab_"+slab[row,j]
                elif row==38 and j in refined:
                    assert br=="wheel_open"
                    module,stage = "Refined2310Row38", "replay_refined_2310"
                elif br == "square":
                    # 16 frozen radius recipes per packet. One worker owns
                    # all three prices (phase, pair and final height) per cell.
                    packet = (cells[j].recipe-1)//16
                    module,stage = f"FutureSquare{row}Part{packet:02}", "supply_square_witness"
                else:
                    packet = j//128
                    module,stage = f"FutureWheel{row}Part{packet:02}", "supply_wheel_witness"
                groups[stage,module].append(j)
        assert coverage == set(range(len(cells)))
        for (stage,module), js in groups.items():
            lp_pending = row==38 and stage=="supply_wheel_witness"
            tasks.append(dict(row1=row, i=row-1, lo=par[0], hi=par[1], stage=stage,
                              module=module, count=len(js), zero_based_inclusive=compress(js),
                              conditional_lp38=compress(j for j in js if j in lp) if lp_pending else "",
                              complement_lp38=compress(j for j in js if j not in lp) if lp_pending else ""))
    write_tsv("cost_jobs.tsv",tasks)
    print(f"{len(tasks)} packets for {sum(t['count'] for t in tasks)} indices in rows 38..17")


if __name__ == "__main__":
    main()
