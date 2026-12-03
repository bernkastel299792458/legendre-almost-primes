import S9High.HarmonicBins
import S9High.SecondaryGram

namespace LegendreP2.Proofs.S9Harmonic
open LegendreP2.Skeleton G25 LegendreP2.Interval Finset
open LegendreP2.Proofs.K2 LegendreP2.Proofs.K2.PhaseSquareA LegendreP2.Proofs.K3
open S9Weighted (Band density roundup roundup_ge)
open private density_le from S9High.HarmonicBins
set_option maxHeartbeats 0
set_option maxRecDepth 160000

structure FlexSlab where
  lowN : ℕ
  highN : ℕ
  lowLog : ℚ
  highLog : ℚ
  sieve : SecondaryGram.Quote
  deriving Repr

def FlexSlab.band (s : FlexSlab) : Band := ⟨s.lowN,s.highN,0,s.lowLog,s.highLog⟩
def FlexSlab.rate (s : FlexSlab) (r : BandRow) (v : ResidualQuote) :=
  unitRate r s.sieve.radius s.highN s.sieve.floor v.base.ratio
def secondaryLimit (r : BandRow) (e : AbelStep) : ℕ := ⌊(expPoint 16 (r.tau*e.lo*r.lo)).lo⌋₊

theorem secondaryLimit_le {r : BandRow} {e : AbelStep} {n q : ℕ} (hp : InCell r n e q)
    (hc : r.Contains (logX n)) (tau : 0 ≤ r.tau) (el : 0 ≤ e.lo) : secondaryLimit r e ≤ q := by
  have le := (expPoint_sound 16 (r.tau*e.lo*r.lo)).1
  push_cast at le
  have bound := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc.1
    (mul_nonneg (Rat.cast_nonneg.mpr tau) (Rat.cast_nonneg.mpr el)))
  have endpt := hp.2
  rw [cut_exponential,mul_right_comm (r.tau:ℝ) (logX n) (e.lo:ℝ)] at endpt
  have h : (expPoint 16 (r.tau*e.lo*r.lo)).lo ≤ (q:ℚ) := by exact_mod_cast le.trans (bound.trans endpt)
  simpa [secondaryLimit] using Nat.floor_le_floor h

def FlexSlab.check (s : FlexSlab) (r : BandRow) (e : AbelStep) (v : ResidualQuote) : Bool :=
  s.sieve.check (secondaryLimit r e) && decide (1 < s.lowN ∧ s.lowN < s.highN ∧ 7 ≤ s.lowLog ∧ s.lowLog ≤ s.highLog ∧
    S8FastLog.lower s.lowN s.lowLog ∧ S8FastLog.upper s.highN s.highLog ∧
    s.sieve.radius+1 ≤ 10000^(Nat.log 10000 (s.sieve.radius+1)+1) ∧ 0 ≤ s.rate r v)
def FlexSlab.cost (s : FlexSlab) (r : BandRow) (e : AbelStep) (v : ResidualQuote) : ℚ :=
  roundup (density v r e s.band * s.rate r v * harmonic s.lowLog s.highLog)

theorem flex_bound {r : BandRow} {e : AbelStep} {v : ResidualQuote} (s : FlexSlab)
    (pe : LegendreInputs.PrimeEstimates) (ok : s.check r e v=true) (n q : ℕ) (A : Finset ℕ)
    (hn : 0 < n) (hq : 0 < q) (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) (top : secondaryLimit r e ≤ q)
    (ell : 0 < (r.tau:ℝ)*r.lo) (ell' : (r.tau:ℝ)*r.lo ≤ (r.tau:ℝ)*logX n)
    (K : 0 ≤ (amplitude r e:ℝ)) (cur : 0 ≤ (curvature r:ℝ))
    (r1 : 1 < (v.base.R:ℝ)) (gpos : 0 < (v.base.gram:ℝ))
    (gramLo : (v.base.gram:ℝ) ≤ gram (gramSupport (v.base.R:ℝ) v.P))
    (logHi : Real.log v.base.R ≤ (v.base.logHi:ℝ)) (qr : (q:ℝ)/(2*n) ≤ (v.base.ratio:ℝ))
    (support : ∀ p ∈ A, p ∈ pairSupport (r.kernel n) (gramSupport (v.base.R:ℝ) v.P) q)
    (bracket : ∀ p ∈ A, s.lowN ≤ p ∧ p < s.highN)
    (weak : ∀ p ∈ A, (r.kernel n).w p ≤ (curvature r:ℝ)*(Real.log p/((r.tau:ℝ)*r.lo))^2) :
    ∑ p ∈ A, pairCoeff (r.kernel n) (gramSupport (v.base.R:ℝ) v.P) (amplitude r e:ℝ) p *
       quotientMass r n (p*q) (fun u => siftIndicator u q) ≤ ((1-(r.delta:ℝ))*(2*n)/q)*(s.cost r e v:ℝ) := by
  simp only [FlexSlab.check,Bool.and_eq_true] at ok
  obtain ⟨secOk,boxOk⟩ := ok
  obtain ⟨one,up,amin,ab,lx,ux,dep,rpos⟩ := of_decide_eq_true boxOk
  obtain ⟨sr,sc,gp,gram⟩ := s.sieve.sound pe secOk
  have lLog := S8FastLog.lower_sound (by omega : 0<s.lowN) lx
  have logH := S8FastLog.upper_sound (by omega : 0<s.highN) ux
  have lowX := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (by omega : 0<s.lowN))).mp lLog
  have upX := (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (by omega : 0<s.highN))).mp logH
  have hLog : Real.log (s.highN-1:ℕ) ≤ (s.highLog:ℝ) := by
    apply (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (by omega))).mpr
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans upX
  let D := density v r e s.band
  have non : 0 ≤ D := le_max_left _ _
  have bound := residual_bin pe r n q s.sieve.radius s.sieve.cut s.highN s.lowLog s.highLog s.sieve.floor v.base.ratio D A
    (pairCoeff (r.kernel n) (gramSupport (v.base.R:ℝ) v.P) (amplitude r e:ℝ)) hn hq hd sr
    (sc.trans top) gp gram qr dep non rpos amin ab
    (fun p hp => ⟨(Finset.mem_filter.mp (support p hp)).2.1, lowX.trans (Nat.cast_le.mpr (bracket p hp).1),
      (Nat.cast_lt.mpr (bracket p hp).2).trans_le upX,(bracket p hp).2.le⟩)
    (fun p hp => ⟨le_max_left _ _,density_le (b := s.band) one lLog hLog (support p hp)
      (bracket p hp).1 (bracket p hp).2 ell ell' K cur r1 gpos gramLo logHi (weak p hp)⟩)
  have del : 0 ≤ 1-(r.delta:ℝ) := by linarith [hd.2]
  exact bound.trans (mul_le_mul_of_nonneg_left ((Rat.cast_le (K:=ℝ)).mpr (roundup_ge _)) (by positivity))

#print axioms flex_bound
end LegendreP2.Proofs.S9Harmonic
