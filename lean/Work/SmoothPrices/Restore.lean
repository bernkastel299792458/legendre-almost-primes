import SmoothPrices.LedgerCore
namespace K1Next.SmoothPrices.Ledger
open LegendreP2.Skeleton LegendreP2.Proofs K1Assembly
noncomputable section

theorem atOld {p : OuterPlan} {values : Heights} {j : ℕ} (noneAt : values[j]?.join=none) :
    (plan p values).jobs[j]?=p.jobs[j]? := by
  rw [atJob]
  cases e : p.jobs[j]? with
  | none => rfl
  | some b => simp [editJob,noneAt]

def old (i : Fin 6) := slots i ++ (if i=0 then K1Repriced.squareJobs else [])

theorem previous (pe : LegendreInputs.PrimeEstimates) {i : Fin 6} {values : Heights}
    {j : ℕ} {b : BlockJob} (listed : j∈old i) (ignored : values[j]?.join=none)
    (idx : (plan (multiPlan i) values).jobs[j]?=some b) :
    ∀s∈b.block.steps,PrimeHeightJob (Q4.k1Row i.val) b s := by
  rw [atOld ignored] at idx
  rcases List.mem_append.mp listed with h|h
  · obtain ⟨d,eq,paid,_⟩ := multi_points h
    exact (Option.some.inj (eq.symm.trans idx) : d=b) ▸ paid
  · by_cases zero : i=0
    · exact multi_square pe ⟨zero,by simpa only [if_pos zero] using h⟩ idx
    · simp only [if_neg zero,List.not_mem_nil] at h

theorem moveOsc {r : BandRow} (p : OuterPlan) (values : Heights)
    (paid : ∀(j:ℕ) (b:BlockJob),p.jobs[j]?=some b → b.model≠.pointwise → OscillationJob r b) :
    ∀b∈(plan p values).jobs,b.model≠.pointwise → OscillationJob r b := by
  intro b hb hm
  obtain ⟨j,idx⟩ := List.mem_iff_getElem?.mp hb
  rw [atJob] at idx
  cases e : p.jobs[j]? with
  | none => simp [e] at idx
  | some d =>
    have eq : editJob values j d=b := by simpa only [e,Option.map_some,Option.some.injEq] using idx
    subst b
    exact (osc values j d).2 (paid j d e (fun h=>hm ((model values j d).trans h)))

structure Prices (r : BandRow) (p : OuterPlan) where
  slots : List ℕ
  paid : ∀ pe : LegendreInputs.PrimeEstimates,∀ j∈slots,∀b,p.jobs[j]?=some b →
    ∀s∈b.block.steps,PrimeHeightJob r b s

theorem assemble {r : BandRow} {p : OuterPlan} {families : List (Prices r p)}
    (check : (List.range p.jobs.length).all (fun j=>families.any (fun f=>f.slots.contains j))=true)
    (pe : LegendreInputs.PrimeEstimates) (b : BlockJob) (bmem : b∈p.jobs) :
    ∀s∈b.block.steps,PrimeHeightJob r b s := by
  obtain ⟨j,idx⟩ := List.mem_iff_getElem?.mp bmem
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp idx
  obtain ⟨f,hf,hj⟩ := List.any_eq_true.mp (List.all_eq_true.mp check j (List.mem_range.mpr bound))
  exact f.paid pe j (List.contains_iff_mem.mp hj) b idx
#print axioms previous
#print axioms moveOsc
#print axioms assemble
end
end K1Next.SmoothPrices.Ledger
