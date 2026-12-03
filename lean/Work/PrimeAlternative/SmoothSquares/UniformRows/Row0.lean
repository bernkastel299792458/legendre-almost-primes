import PrimeAlternative.SmoothSquares.UniformRows.U0W15
import PrimeAlternative.SmoothSquares.UniformRows.U0W20
import PrimeAlternative.SmoothSquares.UniformRows.U0W25
import PrimeAlternative.SmoothSquares.UniformRows.U0W30
import PrimeAlternative.SmoothSquares.UniformRows.U0W35
import PrimeAlternative.SmoothSquares.UniformRows.U0W40
import PrimeAlternative.SmoothSquares.UniformRows.U0W45
import PrimeAlternative.SmoothSquares.UniformRows.U0D99
import PrimeAlternative.SmoothSquares.UniformRows.U0D104
import PrimeAlternative.SmoothSquares.UniformRows.U0G52
import PrimeAlternative.SmoothSquares.UniformRows.U0G64
import PrimeAlternative.SmoothSquares.UniformRows.U0G76
import PrimeAlternative.SmoothSquares.UniformRows.U0G88
import SmoothPrices.OddBridge
namespace PrimeAlternative.SmoothSquares.UniformRows.Row0
open LegendreP2.Skeleton LegendreP2.Proofs
open K1Next.SmoothPrices
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
abbrev r := Q4.k1Row 0
abbrev plan := K1Assembly.multiPlan 0
def slots : List ℕ := [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106]
private theorem existing (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (inside : j∈K1Multi.paidOsc) (b : BlockJob) (hb : plan.jobs[j]?=some b) : Uniform.SquareOsc r b := by
  obtain ⟨v,hv,cert⟩:=K1Multi.funded pe j inside
  have same : v=b := Option.some.inj (hv.symm.trans hb)
  subst b
  intro n hn hc
  have adm:= (LegendreP2.Final.rowsGeometry LegendreP2.Final.k1RowsChecked r (Q4.k1Row_mem 0 (by decide))).1
  have tp : 0<(r.tau:ℝ) := Rat.cast_pos.mpr adm.2.1
  have lp : 0<logX n := (Rat.cast_pos.mpr adm.1).trans_le hc.1
  have dh : (r.delta:ℝ)≤1/2 := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr adm.2.2.2.2.1
  have mass : 0≤r.unitMass n := div_nonneg (mul_nonneg (by linarith) (by positivity)) (mul_pos tp lp).le
  apply (cert.oscillation n hn hc).trans
  exact mul_le_mul_of_nonneg_left ((Rat.cast_le (K:=ℝ)).mpr (show v.block.oscillation≤v.block.oscillation+1/10000 by linarith)) mass
private theorem covers : ∀ k:Fin plan.jobs.length,Uniform.square plan.jobs[k.val]=true → k.val∈slots := by decide +kernel
private theorem by_slot (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (mem : j∈slots) (b : BlockJob) (hb : plan.jobs[j]?=some b) : Uniform.SquareOsc r b := by
  simp only [slots,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact existing pe 15 (by decide +kernel) b hb
  · exact existing pe 16 (by decide +kernel) b hb
  · exact existing pe 17 (by decide +kernel) b hb
  · exact existing pe 18 (by decide +kernel) b hb
  · exact existing pe 19 (by decide +kernel) b hb
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J20.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J21.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J22.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J23.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J24.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J25.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J26.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J27.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J28.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J29.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J30.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J31.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J32.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J33.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J34.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J35.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J36.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J37.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J38.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J39.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J40.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J41.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J42.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J43.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J44.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J45.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J46.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J47.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J48.paid pe
  · exact existing pe 49 (by decide +kernel) b hb
  · exact existing pe 52 (by decide +kernel) b hb
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J53.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J54.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J55.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J56.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J57.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J58.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J59.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J60.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J61.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J62.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J63.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J64.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J65.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J66.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J67.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J68.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J69.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J70.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J71.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J72.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J73.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J74.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J75.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J76.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J77.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J78.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J79.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J80.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J81.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J82.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J83.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J84.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J85.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J86.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J87.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J88.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J89.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J90.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J91.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J92.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J93.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J94.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J95.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J96.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J97.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J98.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J99.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J100.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J101.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J102.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J103.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J104.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J105.paid pe
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;exact UniformRows.R0J106.paid pe
theorem squares (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (b : BlockJob) (hb : plan.jobs[j]?=some b) (sq : Uniform.square b=true) : Uniform.SquareOsc r b := by
  obtain ⟨len, _⟩ := List.getElem?_eq_some_iff.mp hb
  apply by_slot pe j ?_ b hb
  apply covers ⟨j,len⟩
  rw [List.getElem?_eq_getElem len] at hb;cases hb;exact sq
#print axioms squares
theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n) (hc : r.Contains (logX n)) : Good n :=
  Uniform.row0OfSquares pe (squares pe) n hn hc
#print axioms good
end
end PrimeAlternative.SmoothSquares.UniformRows.Row0
