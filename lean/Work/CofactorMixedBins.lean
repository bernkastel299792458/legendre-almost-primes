import CofactorMixedDensity
import EarlyHarmonic

namespace LegendreP2.Proofs.S8CofactorBins
open LegendreP2.Skeleton G25 H25 K2 K2.PhaseSquareA S9Harmonic Finset LegendreP2.Interval
open S8MixedCell (Cert)
open S8CofactorBin (density density_sound Rule)
abbrev Rules := FlexSlab → Rule × Rule
open S9Weighted (roundup roundup_ge)
set_option maxHeartbeats 0

def binRate (r : BandRow) (v : Cert) (s : FlexSlab) : ℚ :=
  unitRate r s.sieve.radius s.highN s.sieve.floor v.ratio

def binCheck (rules : Rules) (r : BandRow) (e : AbelStep) (v : Cert) (s : FlexSlab) : Bool :=
  (rules s).1.check v.big s && (rules s).2.check v.small s && s.sieve.check (secondaryLimit r e) && decide (1 < s.lowN ∧ s.lowN < s.highN ∧
    (9/2 ≤ s.lowLog ∧ (7 ≤ s.lowLog ∨ s.highLog ≤ 11)) ∧ s.lowLog ≤ s.highLog ∧ (expPoint 16 s.lowLog).hi ≤ (s.lowN:ℚ) ∧
    (s.highN:ℚ)≤(expPoint 16 s.highLog).lo ∧
    s.sieve.radius+1≤10000^(Nat.log 10000 (s.sieve.radius+1)+1) ∧ 0≤binRate r v s)

def binCost (rules : Rules) (r : BandRow) (e : AbelStep) (v : Cert) (s : FlexSlab) : ℚ :=
  roundup (density (rules s).1 (rules s).2 v r e s * binRate r v s * S8EarlyHarmonic.fee s.lowLog s.highLog)

/-- Each harmonic bin can use its own restricted secondary Selberg square. -/
theorem bin_bound (rules : Rules) (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (e : AbelStep) (v : Cert) (s : FlexSlab)
    (ok : binCheck rules r e v s=true) (n q : ℕ) (A : Finset ℕ)
    (hn : 0<n) (hq : 0<q) (hd : 0<(r.delta:ℝ) ∧ (r.delta:ℝ)≤1/2) (top : secondaryLimit r e ≤ q)
    (ell : 0<(r.tau:ℝ)*r.lo) (ell' : (r.tau:ℝ)*r.lo ≤ (r.tau:ℝ)*logX n)
    (K : 0≤(amplitude r e:ℝ)) (cur : 0≤(curvature r:ℝ))
    (a0 : 0≤(v.alpha:ℝ)) (a1 : (v.alpha:ℝ)≤1)
    (r1 : 1<(v.big.radius:ℝ)) (gp : 0<(v.big.floor:ℝ)) (g : (v.big.floor:ℝ) ≤ gram (gramSupport (v.big.radius:ℝ) v.big.cut))
    (lr : Real.log v.big.radius ≤ (v.big.logHi:ℝ))
    (aR : 1<(v.small.radius:ℝ)) (ap : 0<(v.small.floor:ℝ)) (ag : (v.small.floor:ℝ) ≤ gram (gramSupport (v.small.radius:ℝ) v.small.cut))
    (la : Real.log v.small.radius ≤ (v.small.logHi:ℝ))
    (qr : (q:ℝ)/(2*n)≤(v.ratio:ℝ))
    (support : ∀ p ∈ A, p ∈ pairSupport (r.kernel n) (gramSupport (v.big.radius:ℝ) v.big.cut) q)
    (range : ∀ p∈A, s.lowN≤p ∧ p<s.highN)
    (weak : ∀ p∈A, (r.kernel n).w p ≤ (curvature r:ℝ)*(Real.log p/((r.tau:ℝ)*r.lo))^2) :
    ∑ p∈A, S8Mixed.shortfall (r.kernel n) (S8Mixed.blend (gramSupport (v.big.radius:ℝ) v.big.cut)
      (gramSupport (v.small.radius:ℝ) v.small.cut) v.alpha) (amplitude r e) p *
      quotientMass r n (p*q) (fun u=>siftIndicator u q) ≤ ((1-(r.delta:ℝ))*(2*n)/q)*(binCost rules r e v s:ℝ) := by
  simp only [binCheck,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨bg,sg⟩,sec⟩,num⟩ := ok
  obtain ⟨one,up,low,high,lx,ux,depth,pos⟩ := of_decide_eq_true num
  obtain ⟨sz,sc,gp2,gram2⟩ := s.sieve.sound pe sec
  have lowX := (expPoint_sound 16 s.lowLog).2.trans ((Rat.cast_le (K:=ℝ)).mpr lx)
  have upX := ((Rat.cast_le (K:=ℝ)).mpr ux).trans (expPoint_sound 16 s.highLog).1
  push_cast at lowX upX
  let f := S8Mixed.shortfall (r.kernel n) (S8Mixed.blend (gramSupport (v.big.radius:ℝ) v.big.cut)
      (gramSupport (v.small.radius:ℝ) v.small.cut) v.alpha) (amplitude r e)
  have b := S8EarlyHarmonic.residual_bin pe r n q s.sieve.radius s.sieve.cut s.highN s.lowLog s.highLog s.sieve.floor
    v.ratio (density (rules s).1 (rules s).2 v r e s) A f hn hq hd sz (sc.trans top) gp2 gram2 qr depth (le_max_left _ _) pos low high
    (fun p hp=>⟨(mem_filter.mp (support p hp)).2.1,lowX.trans (Nat.cast_le.mpr (range p hp).1),
      (Nat.cast_lt.mpr (range p hp).2).trans_le upX,(range p hp).2.le⟩) (by
      intro p hp
      have posp := Nat.cast_pos (α:=ℝ) |>.mpr (mem_filter.mp (support p hp)).2.1.pos
      exact ⟨le_max_left _ _, density_sound (rules s).1 (rules s).2 pe bg sg (range p hp).2.le (support p hp) a0 a1 one (range p hp).1
        ((Real.le_log_iff_exp_le posp).mpr (lowX.trans (Nat.cast_le.mpr (range p hp).1)))
        ((Real.log_le_iff_le_exp posp).mpr ((Nat.cast_le.mpr (range p hp).2.le).trans upX)) ell ell' K cur
        r1 gp g lr aR ap ag la (weak p hp)⟩)
  have del : 0≤1-(r.delta:ℝ) := by linarith [hd.2]
  exact b.trans (mul_le_mul_of_nonneg_left ((Rat.cast_le (K:=ℝ)).mpr (roundup_ge _)) (by positivity))

#print axioms bin_bound
end LegendreP2.Proofs.S8CofactorBins
