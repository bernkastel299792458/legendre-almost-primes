import LegendreP2.Proofs.G27.TightBaseFromLayers
import LegendreP2.Proofs.G27.PriceQueries
import LegendreP2.Proofs.G27.S5Columns

/-! S5 MAIN_S5 §5. One upper Rosser tree per root block. Its tags are
independent of the marked prime, and satisfy both the density and support
bounds. The layer query and every input threshold are rational. -/
noncomputable section
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27

def rootLevel (r : BandRow) (c : S5Cell) := c.level - r.tau*c.hi
def rootRatio (r : BandRow) (c : S5Cell) := rootLevel r c / (r.tau*c.lo)

structure RootQuote where
  height : ℚ
  loss : ℚ
  halfK : ℕ := 0
  fee : ℚ := 0

def rootDensityCheck (r : BandRow) (c : S5Cell) (q : RootQuote) : Bool :=
  decide (0 < r.tau*c.lo ∧ c.lo ≤ c.hi ∧ 28 ≤ r.tau*c.lo*r.lo ∧
    0 ≤ rootLevel r c ∧ 100 ≤ rootLevel r c*r.lo ∧ 2 ≤ rootRatio r c ∧
    0 ≤ r.U-r.V ∧ 0 ≤ q.loss ∧
    (r.U-r.V)*(11230/10000)*(1+q.loss) ≤ 2*c.lo*q.height ∧
    RosserPrice.price .upper (rootRatio r c) ≤ q.loss)

theorem rootCut_exp (r : BandRow) (n : ℕ) (u : ℚ) :
    r.cut n u = Real.exp (((r.tau*u:ℚ):ℝ)*logX n) := by
  change Real.exp ((r.tau:ℝ)*logX n) ^ (u:ℝ) = _
  rw [← Real.exp_mul, Rat.cast_mul]
  congr 1
  ring

theorem rootDensity_sound (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (i : S5Index) (c : S5Cell) (q : RootQuote) (ok : rootDensityCheck (s5Row i) c q = true)
    (n : ℕ) (hc : (s5Row i).Contains (logX n)) :
    let r := s5Row i
    let z := r.cut n c.lo
    let Y := Real.exp ((rootLevel r c:ℝ)*logX n)
    2 < z ∧ z ≤ r.cut n c.hi ∧ 0 ≤ (r.kernel n).W ∧
    ∃ tags : ℕ → ℝ, ModulusCap .upper tags z Y (0.10331*Y) ∧
      (r.kernel n).W*n*densityMain .upper (oddPrimes z) tags Y ≤ r.unitMass n*(q.height:ℝ) := by
  let r := s5Row i
  let z := r.cut n c.lo
  let d := rootLevel r c
  let Y := Real.exp ((d:ℝ)*logX n)
  obtain ⟨ha,hh,h28,hd,h100,hs,hw,hloss,hm,hprice⟩ := of_decide_eq_true ok
  have ht := Rat.cast_pos (K:=ℝ) |>.mpr (s5Frozen i).tau
  have hL : 0 < logX n := (Rat.cast_pos.mpr (s5Frozen i).lo).trans_le hc.1
  have ha' : 0 < ((r.tau*c.lo:ℚ):ℝ) := Rat.cast_pos.mpr ha
  have hd' : 0 ≤ (d:ℝ) := Rat.cast_nonneg.mpr hd
  have h28' : (28:ℝ) ≤ ((r.tau*c.lo:ℚ):ℝ)*logX n :=
    (show (28:ℝ) ≤ ((r.tau*c.lo:ℚ):ℝ)*(r.lo:ℝ) by exact_mod_cast h28).trans
      (mul_le_mul_of_nonneg_left hc.1 ha'.le)
  have h100' : (100:ℝ) ≤ (d:ℝ)*logX n :=
    (show (100:ℝ) ≤ (d:ℝ)*(r.lo:ℝ) by exact_mod_cast h100).trans
      (mul_le_mul_of_nonneg_left hc.1 hd')
  have hz : Real.log z = ((r.tau*c.lo:ℚ):ℝ)*logX n := by rw [show z = _ from rootCut_exp r n c.lo, Real.log_exp]
  have hz0 : 0 < z := by rw [show z = _ from rootCut_exp r n c.lo]; exact Real.exp_pos _
  have hlarge : 463181 < z := hybridThreshold.trans_le
    ((Real.exp_le_exp.mpr (hz ▸ h28')).trans_eq (Real.exp_log hz0))
  have ratio : Real.log Y / Real.log z = (rootRatio r c:ℝ) := by
    rw [hz, show Real.log Y = (d:ℝ)*logX n from Real.log_exp _]
    change _ = ((d/(r.tau*c.lo):ℚ):ℝ)
    rw [Rat.cast_div]
    field_simp [hL.ne', ha'.ne']
  have hw' : (r.kernel n).W = ((r.U-r.V:ℚ):ℝ) := by simp [BandRow.kernel,Greaves.W]
  have hw0 : 0 ≤ (r.kernel n).W := hw' ▸ Rat.cast_nonneg.mpr hw
  obtain ⟨tags,cap,bound⟩ := hybridLossWitness pe rs .upper z Y hlarge
    (h100'.trans (by dsimp [Y]; linarith only [Real.add_one_le_exp ((d:ℝ)*logX n)]))
    (by simp) (by rw [ratio]; simp; exact_mod_cast (show 1 ≤ rootRatio r c by linarith))
  refine ⟨by linarith only [hlarge], ?_, hw0, tags, cap, ?_⟩
  · rw [rootCut_exp,rootCut_exp]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (Rat.cast_le.mpr (mul_le_mul_of_nonneg_left hh (s5Frozen i).tau.le)) hL.le
  have he := tightEulerBounds pe (hz ▸ h28') hz0
  have hzlog : 0 < Real.log z := hz ▸ mul_pos ha' hL
  have eu : 0 ≤ oddEuler z := nonneg_of_mul_nonneg_right
    (show 0 ≤ Real.log z * oddEuler z by linarith only [he.1]) hzlog
  rw [ratio] at bound
  have lh := RosserPrice.price_sound rs .upper (rootRatio r c) q.loss hs hprice (oddPrimes z).card
  have eqn := rs.failure .upper (oddPrimes z) tags Y (fun p hp => (Finset.mem_filter.mp hp).2.1)
  change densityMain .upper (oddPrimes z) tags Y = oddEuler z + 1 * _ at eqn
  have de : densityMain .upper (oddPrimes z) tags Y ≤ oddEuler z*(1+(q.loss:ℝ)) := by
    linarith only [eqn, bound.trans (mul_le_mul_of_nonneg_left lh eu)]
  have hnon : 0 ≤ 1+(q.loss:ℝ) := by linarith only [Rat.cast_nonneg (K:=ℝ) |>.mpr hloss]
  have dens := de.trans (mul_le_mul_of_nonneg_right
    (show oddEuler z ≤ 1.1230 / Real.log z from (le_div_iff₀ hzlog).mpr (by linarith only [he.2])) hnon)
  apply (mul_le_mul_of_nonneg_left dens (mul_nonneg hw0 (Nat.cast_nonneg n))).trans
  have mass : r.unitMass n = 2*n/((r.tau:ℝ)*logX n) := by
    simp only [BandRow.unitMass, show r.delta = 0 from (s5Frozen i).hard, Rat.cast_zero, sub_zero, one_mul]
  rw [hw',hz,mass]
  have hpay : ((r.U-r.V:ℚ):ℝ)*1.1230*(1+(q.loss:ℝ)) ≤ 2*(c.lo:ℝ)*(q.height:ℝ) := by
    have h := Rat.cast_le (K:=ℝ) |>.mpr hm
    norm_num only [Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat] at h
    convert h using 1 <;> norm_num [r]
  have hlo : 0 < (c.lo:ℝ) := pos_of_mul_pos_right (by simpa using ha') ht.le
  have ht' : 0 < (r.tau:ℝ) := ht
  push_cast at *
  field_simp [hL.ne',ht'.ne',hlo.ne']
  nlinarith only [mul_le_mul_of_nonneg_right hpay (Nat.cast_nonneg (α:=ℝ) n)]

end LegendreP2.Proofs.H27b
