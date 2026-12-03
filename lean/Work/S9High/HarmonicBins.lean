import S9High.HarmonicTail
import S9High.OpenTree
namespace LegendreP2.Proofs.S9Harmonic
open LegendreP2.Skeleton G25 LegendreP2.Interval Finset
open LegendreP2.Proofs.K2 LegendreP2.Proofs.K2.PhaseSquareA LegendreP2.Proofs.K3
open S9Weighted (Band density roundup roundup_ge)
set_option maxHeartbeats 0
set_option maxRecDepth 160000
set_option Elab.async false

structure Slab where
  lowN : ℕ
  highN : ℕ
  lowLog : ℚ
  highLog : ℚ
  secondary : ℕ
  secLog : ℚ
  deriving Repr

def Slab.band (s : Slab) : Band := ⟨s.lowN,s.highN,0,s.lowLog,s.highLog⟩
def Slab.G (s : Slab) : ℚ := s.secLog+GramK3.bonus3 s.secondary

def Slab.rate (s : Slab) (r : BandRow) (v : ResidualQuote) := unitRate r s.secondary s.highN s.G v.base.ratio

def Slab.check (s : Slab) (r : BandRow) (v : ResidualQuote) : Bool :=
  decide (1 < s.lowN ∧ s.lowN < s.highN ∧ 7 ≤ s.lowLog ∧ s.lowLog ≤ s.highLog ∧
    (expPoint 16 s.lowLog).hi ≤ (s.lowN:ℚ) ∧ (s.highN:ℚ) ≤ (expPoint 16 s.highLog).lo ∧
    2 ≤ s.secondary ∧ s.secondary ≤ v.P ∧ (expPoint 16 s.secLog).hi ≤ (s.secondary:ℚ) ∧
    0 < s.G ∧ s.secondary+1 ≤ 10000^(Nat.log 10000 (s.secondary+1)+1) ∧ 0 ≤ s.rate r v)

def Slab.cost (s : Slab) (r : BandRow) (e : AbelStep) (v : ResidualQuote) : ℚ :=
  roundup (density v r e s.band * s.rate r v * harmonic s.lowLog s.highLog)

private theorem density_le {C : ℕ} {r : BandRow} {e : AbelStep} {v : ResidualQuote} {b : Band} {p n q : ℕ}
    (aposN : 1 < b.a) (lo : (b.low:ℝ) ≤ Real.log b.a) (hi : Real.log (b.b-1:ℕ) ≤ (b.high:ℝ)) (pp : p ∈ pairSupport (r.kernel n) (gramSupport (v.base.R:ℝ) C) q)
    (lb : b.a ≤ p) (ub : p < b.b)
    (ell : 0 < (r.tau:ℝ)*r.lo) (ell' : (r.tau:ℝ)*r.lo ≤ (r.tau:ℝ)*logX n)
    (K : 0 ≤ (amplitude r e:ℝ)) (cur : 0 ≤ (curvature r:ℝ))
    (r1 : 1 < (v.base.R:ℝ)) (gpos : 0 < (v.base.gram:ℝ))
    (gBound : (v.base.gram:ℝ) ≤ gram (gramSupport (v.base.R:ℝ) C))
    (logHi : Real.log v.base.R ≤ (v.base.logHi:ℝ))
    (wp : (r.kernel n).w p ≤ (curvature r:ℝ)*(Real.log p/((r.tau:ℝ)*r.lo))^2) :
    pairCoeff (r.kernel n) (gramSupport (v.base.R:ℝ) C) (amplitude r e:ℝ) p ≤
      (density v r e b:ℝ) := by
  have apos : (1:ℝ) < b.a := by exact_mod_cast aposN
  have ab : (b.a:ℝ) ≤ p := Nat.cast_le.mpr lb
  have pr := (Finset.mem_filter.mp pp).2.1
  have pb : p ≤ b.b-1 := by omega
  have logub := (Real.log_le_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_le.mpr pb)).trans hi
  have loglb := lo.trans (Real.log_le_log (by positivity : 0 < (b.a:ℝ)) ab)
  have denom : (0:ℝ) < (b.a:ℝ)-1 := sub_pos.mpr apos
  have rho : 1 ≤ (b.a:ℝ)/(b.a-1) := by apply (le_div_iff₀ denom).mpr; linarith
  have fr : (b.a:ℝ) ≤ (b.a:ℝ)/(b.a-1)*(b.a-1) := by rw [div_mul_cancel₀ _ denom.ne']
  have lin : (r.kernel n).w p ≤ Real.log p/((r.tau:ℝ)*r.lo)-r.V := by
    have hh := div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) ell ell'
    change min _ (min (Real.log p/Real.log (Real.exp ((r.tau:ℝ)*logX n)) - _) _) ≤ _
    rw [Real.log_exp]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans (sub_le_sub_right hh _)
  have small : (p:ℝ) < v.base.R := Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp
    (show p ∈ gramSupport (v.base.R:ℝ) C from (Finset.mem_filter.mp pp).1)).1)
  have ratio : (p:ℝ)/((p:ℝ)-1) ≤ (b.a:ℝ)/(b.a-1) := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith only [fr, mul_nonneg (sub_nonneg.mpr rho) (sub_nonneg.mpr ab)]
  have cof := Q7.one_add_coeff_ge (v.base.R:ℝ) C p pr r1 small.le _ ratio _ gpos gBound
    ((v.base.logHi:ℝ)-b.low) (sub_le_sub logHi loglb)
  let u := (b.high:ℝ)/((r.tau:ℝ)*r.lo)
  have xu : Real.log p/((r.tau:ℝ)*r.lo) ≤ u := div_le_div_of_nonneg_right logub ell.le
  have wx : (r.kernel n).w p ≤ min ((r.U:ℝ)-r.V) (min (u-r.V) ((curvature r:ℝ)*u^2)) :=
    le_min (min_le_left _ _) (le_min (lin.trans (sub_le_sub_right xu _))
      (wp.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (Real.log_natCast_nonneg _) ell.le) xu 2) cur)))
  have H := Q7.unpaid_le wx K cof
  unfold density
  push_cast
  simpa only [pairCoeff,u,show (1.48:ℝ) = 37/25 by norm_num] using H


/-- One bin of the actual restricted Selberg pair support. -/
theorem slab_bound {r : BandRow} {e : AbelStep} {v : ResidualQuote} (s : Slab)
    (pe : LegendreInputs.PrimeEstimates) (ok : s.check r v=true) (n q : ℕ) (A : Finset ℕ)
    (hn : 0 < n) (hq : 0 < q) (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) (top : (v.P:ℝ) ≤ q)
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
  obtain ⟨one,up,amin,ab,lx,ux,s2,sc,sl,gp,dep,rpos⟩ := of_decide_eq_true ok
  have lowX := (expPoint_sound 16 s.lowLog).2.trans ((Rat.cast_le (K:=ℝ)).mpr lx)
  have upX := ((Rat.cast_le (K:=ℝ)).mpr ux).trans (expPoint_sound 16 s.highLog).1
  have secX := (expPoint_sound 16 s.secLog).2.trans ((Rat.cast_le (K:=ℝ)).mpr sl)
  push_cast at lowX upX secX
  have lLog : (s.lowLog:ℝ) ≤ Real.log s.lowN := by simpa using Real.log_le_log (Real.exp_pos _) lowX
  have hLog : Real.log (s.highN-1:ℕ) ≤ (s.highLog:ℝ) := by
    apply (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (by omega))).mpr
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans upX
  have secL : (s.secLog:ℝ) ≤ Real.log s.secondary := by simpa using Real.log_le_log (Real.exp_pos _) secX
  have gram : (s.G:ℝ) ≤ LegendreP2.Skeleton.gram (gramSupport (s.secondary:ℝ) s.secondary) := by
    unfold Slab.G
    rw [Rat.cast_add]
    exact (add_le_add secL le_rfl).trans (GramK3.gramBound3 _ (by omega))
  let D := density v r e s.band
  have non : 0 ≤ D := le_max_left _ _
  have bound := residual_bin pe r n q s.secondary s.secondary s.highN s.lowLog s.highLog s.G v.base.ratio D A
    (pairCoeff (r.kernel n) (gramSupport (v.base.R:ℝ) v.P) (amplitude r e:ℝ)) hn hq hd s2
    (sc.trans (Nat.cast_le.mp top)) gp gram qr dep non rpos amin ab
    (fun p hp => ⟨(Finset.mem_filter.mp (support p hp)).2.1, lowX.trans (Nat.cast_le.mpr (bracket p hp).1),
      (Nat.cast_lt.mpr (bracket p hp).2).trans_le upX,(bracket p hp).2.le⟩)
    (fun p hp => ⟨le_max_left _ _,density_le (b := s.band) one lLog hLog (support p hp)
      (bracket p hp).1 (bracket p hp).2 ell ell' K cur r1 gpos gramLo logHi (weak p hp)⟩)
  have del : 0 ≤ 1-(r.delta:ℝ) := by linarith [hd.2]
  exact bound.trans (mul_le_mul_of_nonneg_left ((Rat.cast_le (K:=ℝ)).mpr (roundup_ge _)) (by positivity))

#print axioms slab_bound
end LegendreP2.Proofs.S9Harmonic
