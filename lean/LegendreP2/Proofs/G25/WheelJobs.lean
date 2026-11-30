import LegendreP2.Proofs.G25.Negative
import LegendreP2.Proofs.G25.SmoothedWheel

/-! S9 §5 / S8 FINITE8. Consume an actual modulus or a rational LP at the
shortened window width. A rational amplitude times a normalized count price
pays the height stored in the same cell. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton Finset
noncomputable section

structure WheelPrices where
  amplitude : ℚ
  count : ℚ

def WheelPrices.Fit (t : WheelPrices) (r : BandRow) (e : AbelStep) (n q N : ℕ) : Prop :=
  (r.kernel n).W - (r.kernel n).w q ≤ (t.amplitude:ℝ) ∧
  (N:ℝ) ≤ r.unitMass n * (t.count:ℝ) / q ∧
  t.amplitude*t.count ≤ e.height

def PeriodicWheelPrice (r : BandRow) (e : AbelStep) (n q M B : ℕ) (t : WheelPrices) : Prop :=
  0 < M ∧ (1-(r.delta:ℝ))*(2*n) ≤ (B:ℝ)*q ∧
  (∀ p ∈ M.primeFactors, (p:ℝ) < (r.kernel n).z) ∧
  t.Fit r e n q (wheelCap M B)

def LPWheelPrice (r : BandRow) (e : AbelStep) (n q : ℕ) (w : WheelLP) (t : WheelPrices) : Prop :=
  w.primalOK = true ∧ w.boundsOK = true ∧
  (1-(r.delta:ℝ))*(2*n) ≤ (w.width:ℝ)*q ∧
  (∀ p ∈ (w.W * ∏ j ∈ w.extra, j).primeFactors, (p:ℝ) < (r.kernel n).z) ∧
  t.Fit r e n q ⌊w.cap⌋₊

/-- The parameters of a block may depend on the actual width at n,q. The
selected modulus or LP applies to all translations of that block. -/
def ShiftedWheelJob (r : BandRow) (e : AbelStep) : Prop :=
  ∀ n : ℕ, 1 ≤ n → r.Contains (logX n) → ∀ q : ℕ, InCell r n e q →
    (∃ M B t, PeriodicWheelPrice r e n q M B t) ∨
    (∃ w t, LPWheelPrice r e n q w t)

private theorem payCount (r : BandRow) (e : AbelStep) (n q N : ℕ) (t : WheelPrices)
    (fit : t.Fit r e n q N) (hu : 0 ≤ r.unitMass n)
    (h : quotientMass r n q (fun v => siftIndicator v (r.kernel n).z) ≤ (N:ℝ)) :
    ((r.kernel n).W - (r.kernel n).w q) *
      quotientMass r n q (fun v => siftIndicator v (r.kernel n).z) ≤
        r.unitMass n * e.height / q := by
  let k := r.kernel n
  obtain ⟨ha, hc, hf⟩ := fit
  have ha0 : 0 ≤ k.W - k.w q := sub_nonneg.mpr (min_le_left _ _)
  calc
    _ ≤ (k.W-k.w q)*(N:ℝ) := mul_le_mul_of_nonneg_left h ha0
    _ ≤ (t.amplitude:ℝ)*(r.unitMass n*(t.count:ℝ)/q) :=
      mul_le_mul ha hc (Nat.cast_nonneg _) (ha0.trans ha)
    _ = r.unitMass n * ((t.amplitude*t.count:ℚ):ℝ) / q := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hf) hu) (Nat.cast_nonneg q)

theorem wheelCountJob_of_shifted (wheel : type_of% wheelCap_sound)
    (mask : type_of% wheelMask_bound) (lp : type_of% wheelLP_bound)
    (r : BandRow) (e : AbelStep) (hd : 0 < (r.delta:ℝ))
    (unit : ∀ n : ℕ, 1 ≤ n → r.Contains (logX n) → 0 ≤ r.unitMass n)
    (job : ShiftedWheelJob r e) : WheelCountJob r e := by
  intro n hn hc q hq
  have hp := Nat.prime_of_mem_primesBelow (show q ∈ Nat.primesBelow _ from hq.1)
  rcases job n hn hc q hq with ⟨M,B,t,hM,hw,hcut,fit⟩ | ⟨w,t,primal,bounds,hw,hcut,fit⟩
  · exact payCount r e n q _ t fit (unit n hn hc)
      (quotientMass_le_shifted_cap wheel r n q M B _ hn hp.pos hM hd hw hcut)
  · exact payCount r e n q _ t fit (unit n hn hc)
      (quotientMass_le_shifted_lp mask lp r n q _ w hn hp.pos hd primal bounds hw hcut)

end
end LegendreP2.Proofs.G25
