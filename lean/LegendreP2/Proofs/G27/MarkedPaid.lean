import LegendreP2.Proofs.G27.MarkedShellInputs
import LegendreP2.Proofs.G27.SlabPayment
import LegendreP2.Proofs.G27.SlabChargeRows

/-! S7 [339,340], the twelve actual marked q-inner B+ blocks.
Insert the directed scalar Fourier prices and the occupied prime shell
bounds into the signed lower-tree error. -/
noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton

private theorem paymentParams (i : Fin 15) :
    0 < markedFourierK i/2 ∧ 2*(markedFourierK i/2) = markedFourierK i ∧
    0 ≤ (13/25:ℚ)*markedBlockHi i ∧ 0 ≤ markedWeight (markedBlockHi i) ∧
    0 ≤ markedCountRate i := by
  exact (show ∀ k : Fin 15, 0 < markedFourierK k/2 ∧
    2*(markedFourierK k/2) = markedFourierK k ∧ 0 ≤ (13/25:ℚ)*markedBlockHi k ∧
    0 ≤ markedWeight (markedBlockHi k) ∧ 0 ≤ markedCountRate k by decide +kernel) i

theorem markedSlabPaid (pe : LegendreInputs.PrimeEstimates) (i : Fin 15) (hi : 3 ≤ i.val) :
    MarkedShellBudget i := by
  intro n hn hc
  dsimp only
  intro N hN
  let t : ℚ := (13/25)*markedBlockHi i
  let d : ℚ := markedBlockTotal i-(13/25)*markedBlockHi i
  have hTop : markedPrimeTop i n = Real.exp ((t:ℝ)*logX n) := by
    simpa [markedPrimeTop,t] using tight_cut_at n (markedBlockHi i)
  have hY : markedCommonLevel i n = Real.exp ((d:ℝ)*logX n) := by
    rw [markedCommonLevel,markedLevel,show tightRow.tau=13/25 by rfl]
  obtain ⟨hm,hK,ht,hamp,hb⟩ := paymentParams i
  obtain ⟨hV,hcount,htail⟩ := markedShell_inputs pe i n hc N hN
  have paid := slabShellBudget n (markedFourierK i/2) _ hn hc hm
    (t:ℝ) (d:ℝ) (markedWeight (markedBlockHi i):ℝ) (markedCountRate i:ℝ) 1 (tightMarkedFee i:ℝ)
    (Rat.cast_nonneg.mpr ht) (Rat.cast_nonneg.mpr hamp) (Rat.cast_nonneg.mpr hb)
    _ (markedShells_boxes i n hc) N (by simpa only [←hTop] using hV)
    (by simpa only [←hTop] using hcount)
    (by simpa only [←hTop,one_mul] using htail)
    (by rw [hK]; exact slabMarkedCharge i hi)
  rw [hK, ← hTop, ← hY] at paid
  simpa only [show (0.10331 : ℝ) = 10331/100000 by norm_num] using paid

theorem tightMarkedFourierPaid (pe : LegendreInputs.PrimeEstimates) (f : FourierAPI)
    (i : Fin 15) (hi : 3 ≤ i.val) : MarkedFourierError i :=
  markedFourier_of_shellBudget f i (markedSlabPaid pe i hi)

end LegendreP2.Proofs.G27
