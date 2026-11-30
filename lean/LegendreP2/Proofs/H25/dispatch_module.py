"""Emit a pending price packet or a full conditional row join from cost_jobs.tsv."""
import argparse
from pathlib import Path
import re
import sys

from cost_audit import indices
from cost_jobs import read_tsv
from cost_rows import HERE, read_rows


def render_join(module, row, tasks):
    packets = [d["module"] for d in tasks if d["stage"].startswith("supply_")]
    if not packets or len(set(packets)) != len(packets):
        raise ValueError(f"{module} lacks a unique packet list")
    _, _, cells = read_rows()[row - 1]
    seen = set()
    for task in tasks:
        js = list(indices(task["zero_based_inclusive"]))
        if (int(task["i"]) != row - 1 or len(js) != int(task["count"])
                or js != sorted(set(js)) or seen.intersection(js)):
            raise ValueError(f"incorrect frozen indices in {task['module']}")
        seen.update(js)
    if seen != set(range(len(cells))):
        raise ValueError(f"incomplete dispatch coverage in row {row}")

    base = "Refined2310Row38" if row == 38 else f"Row{row}"
    imports = [f"Row{row}"]
    if base != imports[0]:
        imports.append(base)
    clauses = []
    merge = [f"  let b := {base}.known"]
    owned = [f"  let js := {base}.known.indices"]
    for k, packet in enumerate(packets):
        expected = re.fullmatch(rf"Future(Wheel|Square){row}Part\d{{2}}", packet)
        if expected is None:
            raise ValueError(f"unexpected price-packet name {packet}")
        imports.append(packet)
        clauses.append(f"    (h{k} : {packet}.Jobs)")
        merge.append(f"  let b := b.merge ({packet}.batch h{k})")
        key = "id" if expected[1] == "Wheel" else f"{packet}.Slot.index"
        owned.append(f"  let js := js ∪ ({packet}.slots.map {key}).toFinset")

    preamble = "\n".join("import LegendreP2.Proofs.H25." + name for name in imports)
    params = "\n".join(clauses)
    args = " ".join(f"h{k}" for k in range(len(packets)))
    join = "\n".join(merge + ["  b"])
    locations = "\n".join(owned + ["  js"])
    return f"""{preamble}

/-! S9 §5, L9. Join the verified baseline and all remaining row {row} packets.
The closed coverage check uses exactly the frozen indices of each imported packet. -/
namespace LegendreP2.Proofs.H25.{module}
open LegendreP2.Skeleton LegendreP2.Proofs.G25

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

abbrev row : Fin 38 := {row - 1}

private def owned : Finset ℕ :=
{locations}

private theorem coverage :
    (List.range (packedRow row).codes.length).all (fun j => decide (j ∈ owned)) = true := by
  decide +kernel

def merged
{params} : PaidBatch row :=
{join}

theorem receipt
{params}
    (pe : LegendreInputs.PrimeEstimates) : FrozenRowReceipt row :=
  (merged {args}).completeReceipt pe coverage

end LegendreP2.Proofs.H25.{module}
"""


def render(module):
    tasks = read_tsv(HERE / "cost_jobs.tsv")
    join = re.fullmatch(r"FutureJoin(\d{2})", module)
    if join:
        row = int(join[1])
        return render_join(module, row, [d for d in tasks if int(d["row1"]) == row])
    name = re.fullmatch(r"Future(Wheel|Square)(\d{2})Part(\d{2})", module)
    if name is None:
        raise ValueError("expected FutureWheelNNPartKK, FutureSquareNNPartKK, or FutureJoinNN")
    tasks = [d for d in tasks if d["module"] == module]
    if len(tasks) != 1:
        raise ValueError(f"{module} is not a unique pending packet in cost_jobs.tsv")
    task = tasks[0]
    kind = name[1].lower()
    row = int(task["row1"])
    i = int(task["i"])
    js = list(indices(task["zero_based_inclusive"]))
    if (row != int(name[2]) or i != row - 1 or task["stage"] != f"supply_{kind}_witness"
            or len(js) != int(task["count"]) or not js or js != sorted(set(js))):
        raise ValueError(f"inconsistent dispatch record for {module}")
    _, recipes, cells = read_rows()[i]
    if any(j < 0 or j >= len(cells) or (cells[j].recipe == 0) != (kind == "wheel") for j in js):
        raise ValueError(f"frozen selector disagrees with {module}")
    head = f"""import LegendreP2.Proofs.H25.WorkOrders
import LegendreP2.Proofs.H25.Registry

/-! S9 §5, L9. This packet registers {len(js)} frozen indices in row {row}.
Its batch takes the remaining {kind} price witnesses as an explicit parameter. -/
namespace LegendreP2.Proofs.H25.{module}
open LegendreP2.Skeleton LegendreP2.Proofs.G25

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

abbrev row : Fin 38 := {i}
def code (j : ℕ) : ℕ := ((packedRow row).codes[j]?).getD 0
"""
    if kind == "wheel":
        chunks = [", ".join(map(str, js[k:k + 12])) for k in range(0, len(js), 12)]
        numbers = ",\n  ".join(chunks)
        body = f"""
def slots : List ℕ := [
  {numbers}]

private def registered (j : ℕ) : Prop :=
  (packedRow row).codes[j]? = some (code j) ∧ recipeNumber (code j) = 0

private instance (j : ℕ) : Decidable (registered j) := by unfold registered; infer_instance

private theorem checked : slots.all (fun j => decide (registered j)) = true := by decide +kernel

def Jobs : Prop :=
  ∀ j ∈ slots, WheelCountJob (frozenRow row).band (rowStep row (code j))

def batch (jobs : Jobs) : PaidBatch row :=
  PaidBatch.ofList slots id fun j hj => by
    have h : registered j := of_decide_eq_true (List.all_eq_true.mp checked j hj)
    exact paidIndex_of_wheel h.1 (jobs j hj)
"""
    else:
        lines = []
        for j in js:
            a, b = recipes[cells[j].recipe - 1]
            lines.append(f"  ⟨{j}, {a}, {b}⟩")
        entries = ",\n".join(lines)
        body = f"""
structure Slot where
  index : ℕ
  radius : ℚ
  cutoff : ℚ

def slots : List Slot := [
{entries}]

private def registered (s : Slot) : Prop :=
  let c := code s.index
  (packedRow row).codes[s.index]? = some c ∧ recipeNumber c ≠ 0 ∧
    (packedRow row).squareRadii c = some (s.radius,s.cutoff)

private instance (s : Slot) : Decidable (registered s) := by unfold registered; infer_instance

private theorem checked : slots.all (fun s => decide (registered s)) = true := by decide +kernel

def Jobs : Prop :=
  ∀ s ∈ slots, ∃ t : PhasePrices,
    let r := (frozenRow row).band
    let e := rowStep row (code s.index)
    PhaseErrorJob r e s.radius s.cutoff t ∧ PairCountJob r e s.radius s.cutoff t ∧
      PhaseBudgetJob r e s.radius s.cutoff t

def batch (jobs : Jobs) : PaidBatch row :=
  PaidBatch.ofList slots Slot.index fun s hs => by
    have h : registered s := of_decide_eq_true (List.all_eq_true.mp checked s hs)
    obtain ⟨t,he,hp,hb⟩ := jobs s hs
    exact paidIndex_of_phasePrices h.1 h.2.1 h.2.2 t he hp hb
"""
    return head + body + f"\nend LegendreP2.Proofs.H25.{module}\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", help="one pending packet from cost_jobs.tsv, or FutureJoinNN")
    parser.add_argument("--output", type=Path, help="create a new file (default: UTF-8 stdout)")
    args = parser.parse_args()
    try:
        content = render(args.module)
        if args.output is None:
            sys.stdout.buffer.write(content.encode("utf-8"))
        else:
            with args.output.open("x", encoding="utf-8", newline="\n") as out:
                out.write(content)
    except (ValueError, OSError) as exc:
        parser.exit(1, f"{parser.prog}: {exc}\n")
