import LegendreP2.Proofs.G27.SlabPayment
import LegendreP2.Proofs.G27.RootShellCounts

/-! S7 [339,340]. Each of the 34 Buchstab blocks occupies one prime
shell. This turns the closed scalar slab charge into the signed estimate
for the common tags in the actual quotient windows. -/

noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

def RootSlabCharge (i : Fin 34) : Prop :=
  slabCharge (((13/25)*rootBlockHi i:ℚ):ℝ) ((rootBlockTotal i-(13/25)*rootBlockHi i:ℚ):ℝ)
    ((tightRow.U-tightRow.V:ℚ):ℝ) (rootCountRate i) (rootCountRate i) 1 (rootFourierK i) ≤
    (tightRootFee i:ℝ)

theorem tightRootShellBudget_of_charge (pe : LegendreInputs.PrimeEstimates)
    (i : Fin 34) (price : RootSlabCharge i) :
    TightRootShellBudget i := by
  intro n hn hc
  let t : ℚ := (13/25)*rootBlockHi i
  let σ : ℚ := rootBlockTotal i-t
  let m := rootFourierK i/2
  let a : ℝ := ((tightRow.U-tightRow.V:ℚ):ℝ)
  let b : ℝ := rootCountRate i
  let N := (rootBlockPrimes i n).card
  change slabCharge (t:ℝ) (σ:ℝ) a b b 1 (rootFourierK i) ≤ (tightRootFee i:ℝ) at price
  have he : 2*m = rootFourierK i := by dsimp [m,rootFourierK]; split_ifs <;> decide
  have hm : 0 < m := by dsimp [m,rootFourierK]; split_ifs <;> decide
  have heV : Real.exp ((t:ℝ)*logX n) = rootPrimeTop i n := by
    unfold rootPrimeTop BandRow.cut BandRow.kernel
    dsimp only
    rw [← Real.exp_mul,show tightRow.tau=13/25 by rfl]
    congr 1
    dsimp [t]
    push_cast
    ring
  have heY : Real.exp ((σ:ℝ)*logX n) = rootBlockLevel i n := by
    simp only [σ,t,rootBlockLevel,show tightRow.tau=13/25 by rfl]
  have ha : 0 ≤ a := Rat.cast_nonneg.mpr (by decide +kernel)
  have hw : (tightRow.kernel n).W = a := by simp [a,BandRow.kernel,Greaves.W]
  have hV := (rootPrimeBox i n hc).1
  have hV' : 0 < rootPrimeTop i n := by linarith
  have htag : (0.10331 : ℝ) = 10331/100000 := by norm_num
  have hN : (N:ℝ)/rootPrimeTop i n ≤ b :=
    (rootPrime_density pe i n hc).trans (rootRecipCap_le i)
  have hb : 0 ≤ b := (div_nonneg (Nat.cast_nonneg N) hV'.le).trans hN
  have hpay := slabShellBudget n m 1 hn hc hm (t:ℝ) (σ:ℝ) a b b (tightRootFee i)
    (Rat.cast_nonneg.mpr (by dsimp [t,rootBlockHi]; positivity)) ha hb {0}
    (by simp) (fun _ => N)
    (by simpa [denTop,heV] using hV)
    (by simpa [denTop,heV] using hN)
    (by simpa [heV] using (div_le_iff₀ hV').mp hN)
    (by rw [he]; exact price)
  simpa only [sum_singleton,denTop,pow_zero,div_one,heV,heY,he,hw,htag] using hpay

theorem tightRootBlockFourier_of_charge (pe : LegendreInputs.PrimeEstimates) (f : FourierAPI)
    (i : Fin 34) (price : RootSlabCharge i) : TightRootBlockFourier i :=
  tightRootFourier_of_shellBudget f i (tightRootShellBudget_of_charge pe i price)

end LegendreP2.Proofs.G27
