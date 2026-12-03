import NestedDensity
import EarlyHarmonic

namespace LegendreP2.Proofs.S8ThreeBin
open LegendreP2.Skeleton G25 H25 K2 K2.PhaseSquareA S9Harmonic Finset LegendreP2.Interval
open S9Weighted (roundup roundup_ge)
set_option maxHeartbeats 0

def rate (r : BandRow) (s : FlexSlab) (ratio : ℚ) :=
  unitRate r s.sieve.radius s.highN s.sieve.floor ratio

def check (t : Rules) (v : Chart) (r : BandRow) (e : AbelStep) (s : FlexSlab) (ratio : ℚ) : Bool :=
  t.check v s && s.sieve.check (secondaryLimit r e) && decide (1 < s.lowN ∧ s.lowN < s.highN ∧
   (9/2 ≤ s.lowLog ∧ (7 ≤ s.lowLog ∨ s.highLog ≤ 11)) ∧ s.lowLog ≤ s.highLog ∧
   (expPoint 16 s.lowLog).hi ≤ (s.lowN:ℚ) ∧ (s.highN:ℚ) ≤ (expPoint 16 s.highLog).lo ∧
   s.sieve.radius+1 ≤ 10000^(Nat.log 10000 (s.sieve.radius+1)+1) ∧ 0 ≤ rate r s ratio)

def cost (t : Rules) (v : Chart) (r : BandRow) (e : AbelStep) (s : FlexSlab) (ratio : ℚ) :=
  roundup (fee t v r e s * rate r s ratio * S8EarlyHarmonic.fee s.lowLog s.highLog)

theorem bin_bound (t : Rules) (v : Chart) (r : BandRow) (e : AbelStep) (s : FlexSlab) (ratio : ℚ)
    (pe : LegendreInputs.PrimeEstimates) (ok : check t v r e s ratio=true) (n q : ℕ) (A : Finset ℕ)
    (hn : 0 < n) (hq : 0 < q) (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) (top : secondaryLimit r e ≤ q)
    (ell : 0 < (r.tau:ℝ)*r.lo) (ell' : (r.tau:ℝ)*r.lo ≤ (r.tau:ℝ)*logX n)
    (K : 0 ≤ (amplitude r e:ℝ)) (curve : 0 ≤ (curvature r:ℝ))
    (a0 : 0 ≤ (v.alpha:ℝ)) (a1 : (v.alpha:ℝ) ≤ 1) (b0 : 0 ≤ (v.beta:ℝ)) (b1 : (v.beta:ℝ) ≤ 1)
    (fb : FloorValid v.big) (fm : FloorValid v.mid) (fs : FloorValid v.small)
    (tu : support v.small ⊆ support v.mid) (qr : (q:ℝ)/(2*n) ≤ (ratio:ℝ))
    (within : ∀ p∈A, p∈pairSupport (r.kernel n) (support v.big) q)
    (range : ∀ p∈A, s.lowN ≤ p ∧ p < s.highN)
    (weak : ∀ p∈A, (r.kernel n).w p ≤ (curvature r:ℝ)*(Real.log p/((r.tau:ℝ)*r.lo))^2) :
    ∑ p∈A, S8Mixed.shortfall (r.kernel n) (weights v) (amplitude r e) p*
       quotientMass r n (p*q) (fun u=>siftIndicator u q) ≤ ((1-(r.delta:ℝ))*(2*n)/q)*(cost t v r e s ratio:ℝ) := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨tc,sec⟩,num⟩ := ok
  obtain ⟨one,up,low,high,lx,ux,depth,pos⟩ := of_decide_eq_true num
  obtain ⟨sz,sc,gp,gram⟩ := s.sieve.sound pe sec
  have lowX := (expPoint_sound 16 s.lowLog).2.trans ((Rat.cast_le (K:=ℝ)).mpr lx)
  have upX := ((Rat.cast_le (K:=ℝ)).mpr ux).trans (expPoint_sound 16 s.highLog).1
  push_cast at lowX upX
  let f := S8Mixed.shortfall (r.kernel n) (weights v) (amplitude r e)
  have b := S8EarlyHarmonic.residual_bin pe r n q s.sieve.radius s.sieve.cut s.highN s.lowLog s.highLog s.sieve.floor
    ratio (fee t v r e s) A f hn hq hd sz (sc.trans top) gp gram qr depth (le_max_left _ _) pos low high
    (fun p hp=>⟨(mem_filter.mp (within p hp)).2.1,lowX.trans (Nat.cast_le.mpr (range p hp).1),
       (Nat.cast_lt.mpr (range p hp).2).trans_le upX,(range p hp).2.le⟩) (by
      intro p hp
      have posp : 0 < (p:ℝ) := Nat.cast_pos.mpr (mem_filter.mp (within p hp)).2.1.pos
      exact ⟨le_max_left _ _,fee_sound t pe tc (within p hp) tu a0 a1 b0 b1 one (range p hp).1 (range p hp).2.le
        ((Real.le_log_iff_exp_le posp).mpr (lowX.trans (Nat.cast_le.mpr (range p hp).1)))
        ((Real.log_le_iff_le_exp posp).mpr ((Nat.cast_le.mpr (range p hp).2.le).trans upX))
        ell ell' K curve fb fm fs (weak p hp)⟩)
  have del : 0 ≤ 1-(r.delta:ℝ) := by linarith [hd.2]
  exact b.trans (mul_le_mul_of_nonneg_left ((Rat.cast_le (K:=ℝ)).mpr (roundup_ge _)) (by positivity))

#print axioms bin_bound
end LegendreP2.Proofs.S8ThreeBin
