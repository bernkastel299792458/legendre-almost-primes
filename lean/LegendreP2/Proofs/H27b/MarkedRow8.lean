import LegendreP2.Proofs.H27b.MarkedLocal
import LegendreP2.Proofs.H27b.TailWindow
import LegendreP2.Proofs.H27b.TailMarkedFee

/-! S5 ASSEMBLY §§2,4. All twelve common lower trees on the ray L ≥ 950,
using the normalized shell costs proved on that entire ray. -/
noncomputable section
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

private theorem localChecks :
    (s5Grid 8).marked.all (markedLocalTest 8 markedBook8 markedRule8) = true := by
  decide +kernel

private theorem tailRules : (s5Grid 8).marked.all (fun c => decide
    (Tail.amplitude true c = markAmp (s5Row 8) c.hi ∧
    (markedRule8 c).1 = rootLevel (s5Row 8) c)) = true := by decide +kernel

theorem markedCells8 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    ∀ c ∈ (s5Grid 8).marked, S5MarkedCell 8 (markedModel 8 markedBook8) c := by
  intro c hc
  apply markedLocal_sound pe rs f 8 markedBook8 markedRule8 c (List.all_eq_true.mp localChecks _ hc)
    (fun n => rootFrequency n c) (fun _ n => rootFrequency_pos n c)
  intro _ n hn hrow P hP
  obtain ⟨amp,lev⟩ := of_decide_eq_true (List.all_eq_true.mp tailRules c hc)
  rw [← amp,lev,show (0.10331:ℝ) = 10331/100000 by norm_num]
  exact (Tail.cell_budget pe true c hc n hn hrow P hP).trans
    (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (tailMarkedFee c hc)) (s5Mass_nonneg 8 n hrow))

theorem markedReplay8 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (_tail : TailControl) : S5MarkedReplay 8 := by
  obtain ⟨main,errors⟩ := markedCheck_sound pe 8 markedBook8 markedCheck8
  exact ⟨markedModel 8 markedBook8, markedCells8 pe rs f, main, errors⟩

end LegendreP2.Proofs.H27b
