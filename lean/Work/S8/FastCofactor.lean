import S8.FastCofactorNumbers
import MixedCell
import S9High.FlexChain
import EarlyHarmonic
import MixedCore

namespace ClosedCusp.FastCofactor
open LegendreP2.Skeleton LegendreP2.Proofs G25 K3 Finset
open RestrictedCofactor (Box)
open private support_sub_full from LegendreP2.Proofs.G28.SquarePrice
set_option maxHeartbeats 0
set_option maxRecDepth 160000
def boxCheck (s : Box) (R C B : ℕ) (start : ℚ) : Bool := decide
  (start ≤ s.a ∧ 11 ≤ s.a ∧ s.a ≤ s.b ∧ 1 ≤ s.d ∧ s.d ≤ C ∧
   S8FastLog.lower s.d s.dLog ∧ 0 ≤ s.G ∧
   fits R s.d B s.b=true ∧
   mass s.a s.b (s.mass+s.tier/2/s.a^3+s.tier/2/s.b^3)=true)

def chart (R C B : ℕ) : ℚ → List Box → Bool
  | _, [] => true
  | start, s::ss => boxCheck s R C B start && chart R C B s.b ss

private theorem boxStep (s : Box) {R C B p : ℕ} {cut : ℝ} {start : ℚ}
    (pe : LegendreInputs.PrimeEstimates) (ok : boxCheck s R C B start = true) (p0 : 0<p) (pB : p≤B)
    (lower : (C:ℝ)≤cut) (upper : cut ≤ Real.exp start) :
    gram (gramSupport ((R:ℝ)/p) cut) + (s.credit:ℝ) ≤ gram (gramSupport ((R:ℝ)/p) (Real.exp s.b)) := by
  obtain ⟨sa,eleven,ab,dp,dc,dl,non,fit,hm⟩ := of_decide_eq_true ok
  have ar : (0:ℝ)<s.a := Rat.cast_pos.mpr (by linarith)
  have br : (0:ℝ)<s.b := Rat.cast_pos.mpr (by linarith)
  have er : G28.GramTier (s.a:ℝ) (s.tier:ℝ) := by
    by_cases high : 23 ≤ s.a
    · exact Or.inl ⟨by exact_mod_cast high,by norm_num [Box.tier,high]⟩
    · exact Or.inr ⟨by exact_mod_cast eleven,by norm_num [Box.tier,high]⟩
  have logD' := S8FastLog.lower_sound dp dl
  have gramD : (s.G:ℝ) ≤ gram (gramSupport (s.d:ℝ) s.d) := by
    rw [Box.G,Rat.cast_add]
    exact (add_le_add logD' le_rfl).trans (GramK3.gramBound3 _ dp)

  have cap:=fits_sound fit
  have fits : (s.d:ℝ)*Real.exp s.b ≤ (R:ℝ)/p := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr p0)).mpr
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr pB) (by positivity)).trans cap
  let x := s.mass+s.tier/2/s.a^3+s.tier/2/s.b^3
  have logBound : (x:ℝ) ≤ Real.log ((s.b:ℝ)/s.a) := mass_sound (Rat.cast_pos.mp ar) (Rat.cast_pos.mp br) hm
  rw [Real.log_div br.ne' ar.ne'] at logBound
  have lowerMass : (s.mass:ℝ) ≤ Real.log s.b - Real.log s.a - (s.tier:ℝ)/2/(s.a:ℝ)^3 - (s.tier:ℝ)/2/(s.b:ℝ)^3 := by
    dsimp [x] at logBound
    push_cast at logBound
    linarith
  rw [Box.credit,Rat.cast_mul]
  exact RestrictedCofactor.interval_gap pe _ cut s.d s.a s.b s.tier s.G s.mass er (Rat.cast_le.mpr ab)
    (upper.trans (Real.exp_le_exp.mpr (Rat.cast_le.mpr sa))) ((Nat.cast_le.mpr dc).trans lower)
    (Nat.cast_nonneg _) fits (Rat.cast_nonneg.mpr non) gramD lowerMass

theorem chartSound (pe : LegendreInputs.PrimeEstimates) (ss : List Box) {R C B p : ℕ} {start : ℚ}
    (ok : chart R C B start ss = true) {cut : ℝ} (lower : (C:ℝ) ≤ cut) (upper : cut ≤ Real.exp start)
    (p0 : 0<p) (pB : p ≤ B) :
    gram (gramSupport ((R:ℝ)/p) cut) + ((ss.map Box.credit).sum:ℚ) ≤ gram (gramSupport ((R:ℝ)/p) ((R:ℝ)/p)) := by
  induction ss generalizing cut start with
  | nil =>
    simp only [List.map_nil,List.sum_nil,Rat.cast_zero,add_zero]
    exact Finset.sum_le_sum_of_subset_of_nonneg (support_sub_full _ _) (fun _ _ _ => by positivity)
  | cons s ss ih =>
    simp only [chart,Bool.and_eq_true] at ok
    have hd := boxStep s pe ok.1 p0 pB lower upper
    obtain ⟨sa,_,ab,_⟩ := of_decide_eq_true ok.1
    have next : (C:ℝ) ≤ Real.exp s.b := lower.trans (upper.trans (Real.exp_le_exp.mpr (Rat.cast_le.mpr (sa.trans ab))))
    have tail := ih ok.2 next (le_refl _)
    simp only [List.map_cons,List.sum_cons,Rat.cast_add]
    linarith only [hd,tail]

#print axioms chartSound
end ClosedCusp.FastCofactor


namespace LegendreP2.Proofs.S8FastCofactorBin
open LegendreP2.Skeleton G25 H25 K2 K2.PhaseSquareA S9Harmonic Finset LegendreP2.Interval
open private support_sub_full from LegendreP2.Proofs.G28.SquarePrice
open S8MixedCell (Cert)
set_option maxHeartbeats 0
set_option maxRecDepth 160000

structure Rule where
  start : ℚ
  boxes : List RestrictedCofactor.Box
  deriving Repr
def Rule.credit (v : Rule) := (v.boxes.map RestrictedCofactor.Box.credit).sum
def Rule.check (z : Rule) (s : SecondaryGram.Quote) (b : FlexSlab) : Bool :=
  match z.boxes with
  | [] => true
  | b₀::bs => decide (0 < s.cut ∧ S8FastLog.upper s.cut z.start) &&
      ClosedCusp.FastCofactor.chart s.radius s.cut b.highN z.start (b₀::bs)
theorem Rule.gap (z : Rule) (s : SecondaryGram.Quote) (b : FlexSlab) (pe : LegendreInputs.PrimeEstimates)
    (ok : z.check s b=true) (p : ℕ) (p0 : 0 < p) (pB : p ≤ b.highN) :
    gram (gramSupport ((s.radius:ℝ)/p) s.cut)+(z.credit:ℝ) ≤ gram (gramSupport ((s.radius:ℝ)/p) ((s.radius:ℝ)/p)) := by
  cases hb : z.boxes with
  | nil =>
    simp only [Rule.credit,hb,List.map_nil,List.sum_nil,Rat.cast_zero,add_zero]
    exact Finset.sum_le_sum_of_subset_of_nonneg (support_sub_full _ _) (fun _ _ _ => by positivity)
  | cons b₀ bs =>
    simp only [Rule.check,hb,Bool.and_eq_true,decide_eq_true_eq] at ok
    have bound := (Real.log_le_iff_le_exp (Nat.cast_pos.mpr ok.1.1)).mp (S8FastLog.upper_sound ok.1.1 ok.1.2)
    simpa only [Rule.credit,hb] using ClosedCusp.FastCofactor.chartSound pe (b₀::bs) ok.2 (le_refl _) bound p0 pB

def floorAmp (rule : Rule) (s : SecondaryGram.Quote) (b : FlexSlab) : ℚ :=
  if s.cut ≤ b.lowN then 1 else
    max 0 (min 1 (1 - ((b.lowN:ℚ)/(b.lowN-1))*(s.logHi+37/25-b.lowLog-rule.credit)/s.floor))

def density (big small : Rule) (v : Cert) (r : BandRow) (e : AbelStep) (b : FlexSlab) : ℚ :=
  let x := b.highLog/(r.tau*r.lo)
  let L := (1-v.alpha)*floorAmp big v.big b + v.alpha*floorAmp small v.small b
  max 0 (min (r.U-r.V) (min (x-r.V) (curvature r*x^2)) - amplitude r e*L^2)

private theorem floor_nonneg (rule : Rule) (s : SecondaryGram.Quote) (b : FlexSlab) : 0 ≤ floorAmp rule s b := by
  unfold floorAmp; split
  · norm_num
  · exact le_max_left _ _

/-- The genuine restricted square may be absent at a prime outside its cutoff. -/
theorem floor_sound {s : SecondaryGram.Quote} {b : FlexSlab} {p : ℕ}
    (rule : Rule) (pe : LegendreInputs.PrimeEstimates) (ok : rule.check s b=true) (pMax : p ≤ b.highN)
    (prime : p.Prime) (lower : b.lowN ≤ p) (one : 1<b.lowN)
    (loglow : (b.lowLog:ℝ) ≤ Real.log p)
    (r1 : 1<(s.radius:ℝ)) (gp : 0<(s.floor:ℝ)) (gramLo : (s.floor:ℝ) ≤ gram (gramSupport (s.radius:ℝ) s.cut))
    (maxlog : Real.log s.radius ≤ (s.logHi:ℝ)) :
    (floorAmp rule s b:ℝ) ≤ 1+S8Mixed.supported (gramSupport (s.radius:ℝ) s.cut)
      (selbergCoeff (gramSupport (s.radius:ℝ) s.cut)) p := by
  classical
  let T := gramSupport (s.radius:ℝ) s.cut
  by_cases member : p∈T
  · have pc : p<s.cut := Nat.cast_lt.mp ((mem_filter.mp member).2.2.2 p (Nat.mem_primeFactors.mpr ⟨prime,dvd_rfl,prime.ne_zero⟩))
    have inside : ¬s.cut≤b.lowN := by omega
    have pr : (p:ℝ)<s.radius := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp member).1)
    have apos : (1:ℝ) < b.lowN := by exact_mod_cast one
    have ab : (b.lowN:ℝ) ≤ p := Nat.cast_le.mpr lower
    let rho := (b.lowN:ℝ)/(b.lowN-1)
    have den : 0 < (b.lowN:ℝ)-1 := by linarith
    have rho1 : 1≤rho := (le_div_iff₀ den).mpr (by linarith)
    have eq : rho*(b.lowN-1)=b.lowN := div_mul_cancel₀ _ den.ne'
    have ratio : (p:ℝ)/(p-1) ≤ rho := by
      apply (div_le_iff₀ (by linarith)).mpr
      nlinarith only [eq, mul_nonneg (sub_nonneg.mpr rho1) (sub_nonneg.mpr ab)]
    have base := RestrictedCofactor.coeff_after_gap (s.radius:ℝ) s.cut p prime r1 pr.le rho s.floor ((s.logHi:ℝ)-b.lowLog) rule.credit
      ratio gp gramLo (sub_le_sub maxlog loglow) (rule.gap s b pe ok p prime.pos pMax)
    have mag := (abs_le.mp ((G12.optimal_square T (G12.support_divClosed r1)).2.1 p member)).1
    have zero : 0 ≤ 1+selbergCoeff T p := by linarith
    rw [floorAmp,if_neg inside]
    push_cast
    change _ ≤ 1+S8Mixed.supported T (selbergCoeff T) p
    simp only [S8Mixed.supported,if_pos member]
    apply max_le zero
    apply (min_le_right _ _).trans
    convert base using 1 <;> dsimp [rho,T] <;> ring
  · change _ ≤ 1+S8Mixed.supported T (selbergCoeff T) p
    simp only [S8Mixed.supported,if_neg member,add_zero]
    unfold floorAmp
    split
    · norm_num
    · push_cast
      exact max_le (by norm_num) (min_le_left _ _)

/-- The same marking fee is bounded simultaneously by the two nested support estimates. -/
theorem density_sound {r : BandRow} {e : AbelStep} {v : Cert} {b : FlexSlab} {n q p : ℕ}
    (big small : Rule) (pe : LegendreInputs.PrimeEstimates) (bg : big.check v.big b=true) (sg : small.check v.small b=true) (pMax : p ≤ b.highN)
    (pm : p ∈ pairSupport (r.kernel n) (gramSupport (v.big.radius:ℝ) v.big.cut) q)
    (a0 : 0≤(v.alpha:ℝ)) (a1 : (v.alpha:ℝ)≤1)
    (one : 1 < b.lowN) (lower : b.lowN≤p) (loglow : (b.lowLog:ℝ)≤Real.log p)
    (loghigh : Real.log p≤(b.highLog:ℝ)) (ell : 0<(r.tau:ℝ)*r.lo)
    (ell' : (r.tau:ℝ)*r.lo ≤ (r.tau:ℝ)*logX n)
    (K : 0≤(amplitude r e:ℝ)) (cur : 0≤(curvature r:ℝ))
    (r1 : 1<(v.big.radius:ℝ)) (gp : 0<(v.big.floor:ℝ)) (g : (v.big.floor:ℝ) ≤ gram (gramSupport (v.big.radius:ℝ) v.big.cut))
    (lr : Real.log v.big.radius ≤ (v.big.logHi:ℝ))
    (aR : 1<(v.small.radius:ℝ)) (ap : 0<(v.small.floor:ℝ)) (ag : (v.small.floor:ℝ) ≤ gram (gramSupport (v.small.radius:ℝ) v.small.cut))
    (la : Real.log v.small.radius ≤ (v.small.logHi:ℝ))
    (wp : (r.kernel n).w p ≤ (curvature r:ℝ)*(Real.log p/((r.tau:ℝ)*r.lo))^2) :
    S8Mixed.shortfall (r.kernel n) (S8Mixed.blend (gramSupport (v.big.radius:ℝ) v.big.cut)
      (gramSupport (v.small.radius:ℝ) v.small.cut) v.alpha) (amplitude r e) p ≤ (density big small v r e b:ℝ) := by
  have pr := (mem_filter.mp pm).2.1
  have B := floor_sound big pe bg pMax pr lower one loglow r1 gp g lr
  have A := floor_sound small pe sg pMax pr lower one loglow aR ap ag la
  simp only [S8Mixed.supported,if_pos (mem_filter.mp pm).1] at B
  have cf := add_le_add (mul_le_mul_of_nonneg_left B (sub_nonneg.mpr a1))
    (mul_le_mul_of_nonneg_left A a0)
  rw [← S8Mixed.singleton] at cf
  have z : 0 ≤ (1-(v.alpha:ℝ))*(floorAmp big v.big b:ℝ) + (v.alpha:ℝ)*floorAmp small v.small b :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr a1) (Rat.cast_nonneg.mpr (floor_nonneg _ _ _)))
      (mul_nonneg a0 (Rat.cast_nonneg.mpr (floor_nonneg _ _ _)))
  let x := (b.highLog:ℝ)/((r.tau:ℝ)*r.lo)
  have xu : Real.log p/((r.tau:ℝ)*r.lo) ≤ x := div_le_div_of_nonneg_right loghigh ell.le
  have lin : (r.kernel n).w p ≤ Real.log p/((r.tau:ℝ)*r.lo)-r.V := by
    have hh := div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) ell ell'
    change min _ (min (Real.log p/Real.log (Real.exp ((r.tau:ℝ)*logX n)) - _) _) ≤ _
    rw [Real.log_exp]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans (sub_le_sub_right hh _)
  have w := le_min (min_le_left _ _ : (r.kernel n).w p ≤ (r.U:ℝ)-r.V)
    (le_min (lin.trans (sub_le_sub_right xu _)) (wp.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (Real.log_natCast_nonneg _) ell.le) xu 2) cur)))
  unfold S8Mixed.shortfall density
  push_cast
  exact max_le_max_left 0 (sub_le_sub w (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z cf 2) K))

#print axioms floor_sound
#print axioms density_sound
end LegendreP2.Proofs.S8FastCofactorBin


namespace LegendreP2.Proofs.S8FastCofactorBins
open LegendreP2.Skeleton G25 H25 K2 K2.PhaseSquareA S9Harmonic Finset LegendreP2.Interval
open S8MixedCell (Cert)
open S8FastCofactorBin (density density_sound Rule)
abbrev Rules := FlexSlab → Rule × Rule
open S9Weighted (roundup roundup_ge)
set_option maxHeartbeats 0

def binRate (r : BandRow) (v : Cert) (s : FlexSlab) : ℚ :=
  unitRate r s.sieve.radius s.highN s.sieve.floor v.ratio

def binCheck (rules : Rules) (r : BandRow) (e : AbelStep) (v : Cert) (s : FlexSlab) : Bool :=
  (rules s).1.check v.big s && (rules s).2.check v.small s && s.sieve.check (secondaryLimit r e) && decide (1 < s.lowN ∧ s.lowN < s.highN ∧
    (9/2 ≤ s.lowLog ∧ (7 ≤ s.lowLog ∨ s.highLog ≤ 11)) ∧ s.lowLog ≤ s.highLog ∧ S8FastLog.lower s.lowN s.lowLog ∧
    S8FastLog.upper s.highN s.highLog ∧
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
  have lp : 0 < (s.lowN:ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 0 < (s.highN:ℝ) := Nat.cast_pos.mpr (by omega)
  have lowX := (Real.le_log_iff_exp_le lp).mp (S8FastLog.lower_sound (Nat.cast_pos.mp lp) lx)
  have upX := (Real.log_le_iff_le_exp hp).mp (S8FastLog.upper_sound (Nat.cast_pos.mp hp) ux)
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
end LegendreP2.Proofs.S8FastCofactorBins

namespace LegendreP2.Proofs.S8FastCofactorTree
open LegendreP2.Skeleton LegendreP2.Interval G25 H25 K2 K2.PhaseSquareA Finset S9Weighted S9Wide
open S8MixedCell (Cert bill)
open S9Harmonic (FlexSlab secondaryLimit_le)
open S8FastCofactorBins
set_option maxHeartbeats 0
set_option maxRecDepth 180000
set_option Elab.async false

def extra (rules : Rules) (r : BandRow) (e : AbelStep) (v : Cert) (ss : List FlexSlab) : ℚ :=
  (ss.map (binCost rules r e v)).sum

def check (rules : Rules) (v : Cert) (start : ℕ) (ss : List FlexSlab) (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  geometryCheck r hi e && v.proxy.radiusCheck r e && v.proxy.widthCheck r e &&
  v.big.check v.big.cut && v.small.check v.big.cut &&
  decide (v.small.radius≤v.big.radius ∧ 0≤v.alpha ∧ v.alpha≤1 ∧
    (start:ℚ) ≤ (expPoint 16 (r.tau*r.a*r.lo)).lo ∧
    bill v r e hi+(r.tau*hi)*extra rules r e v ss ≤ e.height) &&
  (FlexTail.chain v.big.cut start ss && ss.all fun s=> binCheck rules r e v s && decide (0≤binCost rules r e v s))

private theorem log_upper {v : SecondaryGram.Quote} {cap : ℕ} (tested : v.check cap=true) (r1 : 1<(v.radius:ℝ)) :
    Real.log v.radius ≤ (v.logHi:ℝ) := by
  obtain ⟨_,_,_,_,_,up,_⟩ := of_decide_eq_true tested
  exact S8FastLog.upper_sound (by exact_mod_cast (zero_lt_one.trans r1)) up

private theorem finish (r : BandRow) (n q : ℕ) (C H F h : ℝ)
    (hn : 0<n) (hq : 0<q) (d1 : (r.delta:ℝ)≤1/2) (ell : 0<(r.tau:ℝ)*logX n)
    (bound : (r.tau:ℝ)*logX n ≤ H) (fp : 0≤F) (cost : C+H*F ≤ h) :
    r.unitMass n*C/q + ((1-(r.delta:ℝ))*(2*n)/q)*F ≤ r.unitMass n*h/q := by
  have d : 0≤1-(r.delta:ℝ) := by linarith
  let E := (r.tau:ℝ)*logX n
  have M : 0≤r.unitMass n/(q:ℝ) := by
    change 0≤((1-(r.delta:ℝ))*(2*n)/((r.tau:ℝ)*logX n))/(q:ℝ);positivity
  have expr : (1-(r.delta:ℝ))*(2*n)/(q:ℝ) = r.unitMass n/q*E := by
    change _ = ((1-(r.delta:ℝ))*(2*n)/E)/(q:ℝ)*E
    field_simp [show E≠0 from ell.ne',(Nat.cast_pos.mpr hq : 0<(q:ℝ)).ne'] <;> ring
  rw [expr]
  calc
    _ = r.unitMass n/q*(C+E*F) := by ring
    _ ≤ r.unitMass n/q*h := mul_le_mul_of_nonneg_left ((add_le_add (le_refl C) (mul_le_mul_of_nonneg_right bound fp)).trans cost) M
    _ = r.unitMass n*h/q := by ring
theorem leaf (rules : Rules) (pe : LegendreInputs.PrimeEstimates) (v : Cert) (start : ℕ) (ss : List FlexSlab) {r : BandRow} {e : AbelStep} {hi : ℚ}
    (hh : r.hi=some hi) (tested : check rules v start ss r hi e=true) (n : ℕ) (hn : 1≤n)
    (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ)<(r.kernel n).y) : singletonPaid r n e := by
  classical
  simp only [check,Bool.and_eq_true] at tested
  obtain ⟨⟨⟨⟨⟨⟨geo,rad⟩,wid⟩,main⟩,aux⟩,all⟩,chain,allBins⟩ := tested
  obtain ⟨leR,a0,a1,az,pay⟩ := of_decide_eq_true all
  obtain ⟨bigSize,_,bigPos,bigGram⟩ := SecondaryGram.Quote.sound pe main
  obtain ⟨smallSize,leC,smallPos,smallGram⟩ := SecondaryGram.Quote.sound pe aux

  have hr : 1<(v.big.radius:ℝ) := by exact_mod_cast bigSize
  have haR : 1<(v.small.radius:ℝ) := by exact_mod_cast smallSize
  have BL := log_upper main hr
  have AL := log_upper aux haR
  obtain ⟨C2,_,_,_,_,_,_⟩ := of_decide_eq_true main
  have ag : 0≤(v.alpha:ℝ) := Rat.cast_nonneg.mpr a0
  have ag' : (v.alpha:ℝ)≤1 := by exact_mod_cast a1
  have good (s : FlexSlab) (hs : s∈ss) : binCheck rules r e v s=true ∧ 0≤binCost rules r e v s := by
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp allBins s hs
  simp only [geometryCheck,decide_eq_true_eq] at geo
  obtain ⟨hl,_,ht,hd,hd',ha,he0,_,he1,hx,hcur,hamp⟩ := geo
  simp only [Quote.radiusCheck,decide_eq_true_eq,Cert.proxy] at rad
  simp only [Quote.widthCheck,decide_eq_true_eq,Cert.proxy] at wid
  have ellmin : 0 < (r.tau:ℝ)*r.lo := mul_pos (Rat.cast_pos.mpr ht) (Rat.cast_pos.mpr hl)
  have K0 : 0 ≤ (amplitude r e:ℝ) := (Rat.cast_pos.mpr hamp).le
  have dpos : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ)≤1/2 := by refine ⟨Rat.cast_pos.mpr hd,?_⟩; simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr hd')
  have zExp : Real.exp ((r.tau:ℝ)*r.a*r.lo) ≤ (r.kernel n).z := by
    change _ ≤ r.cut n r.a
    rw [cut_exponential,mul_right_comm (r.tau:ℝ) (logX n) (r.a:ℝ)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc.1 (mul_nonneg (Rat.cast_pos.mpr ht).le (Rat.cast_nonneg.mpr ha)))
  have z0 := ((Rat.cast_le (K:=ℝ)).mpr az).trans (expPoint_sound 16 (r.tau*r.a*r.lo)).1
  push_cast at z0
  have atZ := z0.trans zExp
  intro q hp hlow
  have mem : InCell r n e q := ⟨hp,hlow⟩
  have prime := Nat.prime_of_mem_primesBelow (show q ∈ Nat.primesBelow _ from hp)
  obtain ⟨hz,hy⟩ := domain q mem
  have dom := MomentDomainA.verify (R := (v.big.cut:ℚ)) (Q := v.ratio) hh hn hc mem hl ht ha
    he0 he1 hx hcur (Nat.cast_nonneg _) (of_decide_eq_true wid).1.le (of_decide_eq_true rad).1 (of_decide_eq_true rad).2 (of_decide_eq_true wid).2
  let A := pairSupport (r.kernel n) (gramSupport (v.big.radius:ℝ) v.big.cut) q
  let f := S8Mixed.shortfall (r.kernel n) (S8Mixed.blend (gramSupport (v.big.radius:ℝ) v.big.cut)
      (gramSupport (v.small.radius:ℝ) v.small.cut) v.alpha) (amplitude r e)
  let X := (1-(r.delta:ℝ))*(2*n)/q
  have lower (p : ℕ) (m : p∈A) : start≤p := Nat.cast_le.mp (atZ.trans (mem_filter.mp m).2.2.1)
  have upper (p : ℕ) (m : p∈A) : p<v.big.cut := by
    have pr := (mem_filter.mp m).2.1
    exact Nat.cast_lt.mp ((mem_filter.mp (mem_filter.mp m).1).2.2.2 p (Nat.mem_primeFactors.mpr ⟨pr,dvd_rfl,pr.ne_zero⟩))
  have atCut (p : ℕ) (m : p∈A) : p∈pairSupport (r.kernel n) (gramSupport (v.big.cut:ℝ) v.big.cut) q :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr (Nat.cast_lt.mpr (upper p m))),
      (mem_filter.mp (mem_filter.mp m).1).2⟩,(mem_filter.mp m).2⟩
  have cap := FlexTail.sum_slabs ss start v.big.cut chain A (fun p=>f p*quotientMass r n (p*q) (fun z=>siftIndicator z q)) X
    (fun s=>(binCost rules r e v s:ℝ)) lower upper (by
      intro s hs J sub on
      exact bin_bound rules pe r e v s (good s hs).1 n q J hn prime.pos dpos (secondaryLimit_le mem hc ht.le he0)
        ellmin dom.ell_lo K0 (Rat.cast_nonneg.mpr hcur) ag ag' hr (Rat.cast_pos.mpr bigPos) bigGram BL
        haR (Rat.cast_pos.mpr smallPos) smallGram AL dom.quotient (fun p hp=>sub hp) on
        (fun p hp=>by simpa [curvature] using dom.prime_weight p (by simpa only [Rat.cast_natCast] using atCut p (sub hp))))
  have listEq : (extra rules r e v ss:ℝ)=(ss.map fun s=>(binCost rules r e v s:ℝ)).sum := by
    unfold extra;push_cast;simp [Function.comp_def]
  have e0 : 0≤(extra rules r e v ss:ℝ) := by
    rw [listEq];apply List.sum_nonneg;intro a ma
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ma
    exact Rat.cast_nonneg.mpr (good s hs).2
  rw [←listEq] at cap
  have core := S8Mixed.core pe r n q v.big.radius v.big.cut v.small.radius v.small.cut hn ⟨prime,hz,hy⟩ hk dpos (by omega) (by omega) leR leC
    ⟨Nat.cast_pos.mpr (by omega),by simpa only [Rat.cast_natCast] using dom.cut⟩ v.alpha (amplitude r e) v.ratio v.big.floor v.small.floor ((r.tau:ℝ)*hi) (bill v r e hi)
    ag ag' K0 dom.amp (Rat.cast_pos.mpr bigPos) bigGram (Rat.cast_pos.mpr smallPos) smallGram dom.ell_pos dom.ell_hi dom.quotient
    (by unfold bill;push_cast;rfl)
  apply (core.trans (add_le_add le_rfl cap)).trans
  apply finish r n q _ _ _ _ hn prime.pos dpos.2 dom.ell_pos dom.ell_hi e0
  exact_mod_cast pay
inductive Tree where
  | leaf (rules : Rules) (v : Cert) (start : ℕ) (ss : List FlexSlab)
  | split (l h : Tree)

def verify : Tree → BandRow → ℚ → AbelStep → Bool
  | .leaf rules v start ss,r,h,e => check rules v start ss r h e
  | .split l u,r,h,e => let m:=(r.lo+h)/2; verify l (restrictWindow r r.lo m) m e && verify u (restrictWindow r m h) h e

theorem treeSound (pe : LegendreInputs.PrimeEstimates) (t : Tree)
    {r : BandRow} {e : AbelStep} {hi : ℚ}
    (hh : r.hi = some hi) (ok : verify t r hi e = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  induction t generalizing r hi with
  | leaf rules v start ss => exact leaf rules pe v start ss hh ok n hn hc hk domain
  | split l h ihl ihr =>
    simp only [verify,Bool.and_eq_true] at ok
    let m := (r.lo+hi)/2
    by_cases hm : logX n ≤ (m:ℝ)
    · exact ihl (r := restrictWindow r r.lo m) rfl ok.1
        ⟨hc.1,by simpa [restrictWindow] using hm⟩ hk domain
    · exact ihr (r := restrictWindow r m hi) rfl ok.2
        ⟨le_of_not_ge hm,by simpa [restrictWindow] using hc.2 hi (by simp [hh])⟩ hk domain

/-- Physical pointwise fee on any admissible Greaves interval from a finite Q5 tree. -/
theorem priceJob (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (j : BlockJob) (e : AbelStep)
    (hi : ℚ) (t : Tree) (hh : r.hi=some hi) (point : j.model=.pointwise)
    (geo : r.Admissible) (degree : r.DegreeOK) (lo : r.a ≤ e.lo) (up : e.hi ≤ r.U)
    (check : verify t r hi e = true) : PrimeHeightJob r j e := by
  intro n hn hc q hq hs
  have hk := (G21.band_geometry r n hn hc geo degree).1
  have paid := treeSound pe t hh check n hn hc hk (by
    intro p hp
    have a : r.cut n r.a ≤ r.cut n e.lo := Real.rpow_le_rpow_of_exponent_le hk.base.le (by exact_mod_cast lo)
    have b : r.cut n e.hi ≤ r.cut n r.U := Real.rpow_le_rpow_of_exponent_le hk.base.le (by exact_mod_cast up)
    exact ⟨a.trans hp.2, ((G22.mem_primesLT_iff.mp hp.1).2).trans_le b⟩)
  rw [point]
  simpa only [OuterKernel.remainderAt,add_zero] using paid q hq hs

#print axioms treeSound
#print axioms priceJob
end LegendreP2.Proofs.S8FastCofactorTree



namespace LegendreP2.Proofs.S8FastCofactorTree
open LegendreP2.Skeleton H25

/-- Compose children whose numerical midpoint and parent intervals have already been normalized. -/
theorem windowNode (r : BandRow) (l m h : ℚ) (e : AbelStep) (t u : Tree)
    (mid : (l+h)/2=m)
    (left : verify t (restrictWindow r l m) m e=true)
    (right : verify u (restrictWindow r m h) h e=true) :
    verify (.split t u) (restrictWindow r l h) h e=true := by
  simp only [verify,Bool.and_eq_true]
  change verify t (restrictWindow r l ((l+h)/2)) ((l+h)/2) e=true ∧
    verify u (restrictWindow r ((l+h)/2) h) h e=true
  rw [mid];exact ⟨left,right⟩

#print axioms windowNode
end LegendreP2.Proofs.S8FastCofactorTree
