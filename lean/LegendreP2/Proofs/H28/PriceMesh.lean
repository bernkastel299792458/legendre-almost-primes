import LegendreP2.Proofs.H28.PriceGram
import LegendreP2.Proofs.G28.FullGramSlab
import LegendreP2.Interval.Tactic
import LegendreP2.Proofs.H28.PriceReciprocal
import LegendreP2.Proofs.H28.PricePeakBand
import LegendreP2.Proofs.H28.PriceStrip
import LegendreP2.Proofs.H28.PricePairs
import LegendreP2.Proofs.G28.RestrictedPrice
import LegendreP2.Proofs.G03.Bridge
import LegendreP2.Primes.Abel
import LegendreP2.Proofs.G28.SquarePrice
import LegendreP2.Proofs.G13.G2b
import LegendreP2.Proofs.G28.TightSquare54
import LegendreP2.Proofs.G28.RestrictedSlab
import LegendreP2.Proofs.G28.GramMass
import LegendreP2.Proofs.G12.Support

/-! S7 §IV. Common prime-bin mesh, Selberg discount, and adaptive secondary estimates. -/

/-! S7 §IV. Bounds for a secondary square with dyadic integer radius
in a logarithmic window. All logarithmic errors here are one-sided. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 LegendreP2.Interval
noncomputable section

theorem logDyadic (k : ℕ) :
    (k:ℝ)*0.69314 ≤ Real.log ((2^k:ℕ):ℝ) ∧ Real.log ((2^k:ℕ):ℝ) ≤ (k:ℝ)*0.69315 := by
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have lnlo : (0.69314:ℝ) ≤ Real.log 2 := by
    apply (Real.le_log_iff_exp_le (by norm_num)).mpr
    rw [show (0.69314:ℝ)=34657/50000 by norm_num]
    exact (by interval_cert 18 12 : Real.exp (34657/50000) < (2:ℝ)).le
  have lnhi : Real.log (2:ℝ) ≤ 0.69315 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    rw [show (0.69315:ℝ)=13863/20000 by norm_num]
    exact (by interval_cert 18 12 : (2:ℝ) < Real.exp (13863/20000)).le
  exact ⟨mul_le_mul_of_nonneg_left lnlo (Nat.cast_nonneg _),mul_le_mul_of_nonneg_left lnhi (Nat.cast_nonneg _)⟩

theorem dyadicGram (sq : SelbergAPI) (k : ℕ) (g : ℚ)
    (large : 40 ≤ (k:ℚ)*0.69314) (budget : g ≤ (k:ℚ)*0.69314+1.331) :
    (g:ℝ) ≤ gram (gramSupport ((2^k:ℕ):ℝ) ((2^k:ℕ):ℝ)) := by
  let N : ℝ := ((2^k:ℕ):ℝ)
  have np : 0 < N := by dsimp [N]; positivity
  have lb := (logDyadic k).1
  change (k:ℝ)*0.69314 ≤ Real.log N at lb
  have k40 := (Rat.cast_le (K := ℝ)).mpr large
  have cap := (Rat.cast_le (K := ℝ)).mpr budget
  push_cast at k40 cap
  have nl : 40 ≤ Real.log N := k40.trans lb
  have n1 : 1 ≤ N := by
    change 1 ≤ ((2^k:ℕ):ℝ)
    exact_mod_cast (show 1 ≤ (2:ℕ)^k from pow_pos (by decide : 0 < (2:ℕ)) k)
  have base := (sq.full N n1).2.2
  have err : N^(-(1/3:ℝ)) ≤ (0.00008:ℝ) := by
    rw [Real.rpow_def_of_pos np]
    apply (Real.exp_le_exp.mpr (show Real.log N*-(1/3:ℝ) ≤ -13 by linarith only [nl])).trans
    rw [Real.exp_neg]
    have h : (12500:ℝ) < Real.exp 13 := by interval_cert 32 16
    exact (inv_anti₀ (by norm_num : 0 < (12500:ℝ)) h.le).trans (by norm_num)
  linarith only [cap,lb,base,err]

/-- Lower bound for the actual window width, uniform in its exterior prime. -/
theorem slabWidth (tau v low b : ℚ) (minimum n q : ℕ) (ell : ℝ)
    (ck : 0 < tau ∧ 0 ≤ 1/(2*tau)-v ∧ b ≤ (1/(2*tau)-v)*low ∧
      (minimum:ℚ) ≤ 2*(expPoint 16 b).lo)
    (hn : 0<n) (hq : 0<q) (left : (low:ℝ) ≤ ell) (form : ell=(tau:ℝ)*logX n)
    (qbound : Real.log q ≤ v*ell) : (minimum:ℝ) ≤ 2*(n:ℝ)/q := by
  obtain ⟨tp,pos,bound,exp⟩ := ck
  have cast {a c : ℚ} (h : a ≤ c) : (a:ℝ) ≤ c := Rat.cast_le.mpr h
  have tp' := Rat.cast_pos (K := ℝ) |>.mpr tp
  have ph := cast pos
  have bh := cast bound
  have eh := cast exp
  push_cast at ph bh eh
  have ln : logX n = 2*Real.log n := by simp [logX,Real.log_pow]
  rw [ln] at form
  have xx : (1/(2*(tau:ℝ)))*ell = Real.log n := by
    rw [form]; field_simp [tp'.ne']
  have g := bh.trans (mul_le_mul_of_nonneg_left left ph)
  rw [sub_mul,xx] at g
  have delta : (b:ℝ) ≤ Real.log n-Real.log q := by linarith only [g,qbound]
  have en := (expPoint_sound 16 b).1.trans (Real.exp_le_exp.mpr delta)
  rw [Real.exp_sub,Real.exp_log (by exact_mod_cast hn),Real.exp_log (by exact_mod_cast hq)] at en
  exact (eh.trans (mul_le_mul_of_nonneg_left en (by norm_num))).trans_eq (by ring)

#print axioms dyadicGram
#print axioms slabWidth
end
end LegendreP2.Proofs.H28

/-! S7 §IV. Add adjacent half-open marked-prime bands, preserving their
actual prime sets, to obtain the remaining cell charge. -/
namespace LegendreP2.Proofs.H28
open Finset
noncomputable section

def betweenMarks (P : Finset ℕ) (x : ℕ → ℝ) (a b : ℚ) : Finset ℕ :=
  P.filter fun p => (a:ℝ) ≤ x p ∧ x p < (b:ℝ)

theorem between_split (P : Finset ℕ) (x f : ℕ → ℝ) (a b c : ℚ) (lo : a ≤ b) (hi : b ≤ c) :
    (∑ p ∈ betweenMarks P x a c, f p) =
      (∑ p ∈ betweenMarks P x a b, f p) + (∑ p ∈ betweenMarks P x b c, f p) := by
  have ab : (a:ℝ) ≤ b := by exact_mod_cast lo
  have bc : (b:ℝ) ≤ c := by exact_mod_cast hi
  have union : betweenMarks P x a c = betweenMarks P x a b ∪ betweenMarks P x b c := by
    ext p
    simp only [betweenMarks,mem_filter,mem_union]
    constructor
    · rintro ⟨hp,l,r⟩
      rcases lt_or_ge (x p) (b:ℝ) with h | h
      · exact Or.inl ⟨hp,l,h⟩
      · exact Or.inr ⟨hp,h,r⟩
    · rintro (⟨hp,l,r⟩ | ⟨hp,l,r⟩)
      · exact ⟨hp,l,r.trans_le bc⟩
      · exact ⟨hp,ab.trans l,r⟩
  rw [union,sum_union]
  apply disjoint_left.mpr
  intro p hp hq
  exact (mem_filter.mp hp).2.2.not_ge (mem_filter.mp hq).2.1

structure MarkTile where
  hi : ℚ
  quadPoint : ℚ
  linePoint : ℚ
  logRatio : ℚ
  maxPrime : ℕ

def meshCheck (test : ℚ → MarkTile → Prop) [∀ a t, Decidable (test a t)]
    (a b : ℚ) : List MarkTile → Bool
  | [] => decide (a=b)
  | t::ts => decide (a ≤ t.hi ∧ t.hi ≤ b ∧ test a t) && meshCheck test t.hi b ts

def meshPrice (fee : ℚ → MarkTile → ℚ) (a : ℚ) : List MarkTile → ℚ
  | [] => 0
  | t::ts => fee a t + meshPrice fee t.hi ts

theorem meshPrice_sound (test : ℚ → MarkTile → Prop) [∀ a t, Decidable (test a t)]
    (P : Finset ℕ) (x f : ℕ → ℝ) (scale : ℝ) (fee : ℚ → MarkTile → ℚ)
    (per : ∀ a t, test a t → (∑ p ∈ betweenMarks P x a t.hi, f p) ≤ scale*fee a t)
    (a b : ℚ) (ts : List MarkTile) (ck : meshCheck test a b ts = true) :
    (∑ p ∈ betweenMarks P x a b, f p) ≤ scale*meshPrice fee a ts := by
  induction ts generalizing a with
  | nil =>
    have eq : a=b := of_decide_eq_true ck
    subst b
    have empty : betweenMarks P x a a = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact (mem_filter.mp hp).2.2.not_ge (mem_filter.mp hp).2.1
    simp [empty,meshPrice]
  | cons t ts ih =>
    simp only [meshCheck,Bool.and_eq_true,decide_eq_true_eq] at ck
    obtain ⟨⟨lo,hi,valid⟩,rest⟩ := ck
    rw [between_split P x f a t.hi b lo hi,meshPrice,Rat.cast_add,mul_add]
    exact add_le_add (per a t valid) (ih _ rest)

#print axioms meshPrice_sound
end
end LegendreP2.Proofs.H28

/-! S7 §IV. For an arbitrary restricted secondary square, price the
whole bin against its actual harmonic mass. The result can be summed
by parts before the individual Mertens errors are inserted. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 LegendreInputs Finset
noncomputable section

theorem stripHarmonic (sq : SelbergAPI) (r : BandRow) (n q : ℕ) (S P : Finset ℕ)
    (w : ℕ → ℝ) (M A G E W : ℝ)
    (hn : 0 < n) (hq : 0 < q) (hard : r.delta=0) (closed : divClosed S)
    (cut : ∀ d ∈ S, ∀ a ∈ d.primeFactors, (a:ℝ) < q)
    (size : 0 < W ∧ W ≤ 2*(n:ℝ)/q)
    (gram : 0 < G ∧ G ≤ Skeleton.gram S)
    (norm : 0 ≤ E ∧ (∑ m ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) m|) ≤ E)
    (members : ∀ p ∈ P, 0 < p ∧ (p:ℝ) ≤ M ∧ 0 ≤ w p ∧ w p ≤ A) :
    (∑ p ∈ P, w p*quotientTotal r n (q*p) (fun b => siftIndicator b q)) ≤
      (2*(n:ℝ)/q)*(A*(1/G+M*E/W))*(∑ p ∈ P, (p:ℝ)⁻¹) := by
  let H := 2*(n:ℝ)/q
  have hp : 0 ≤ H := size.1.le.trans size.2
  have verify := secondarySquares sq r n q P w (fun _ => S) (fun _ => G) (fun _ => E)
    hn hq hard (fun p pp => ⟨(members p pp).1,(members p pp).2.2.1⟩)
    (fun _ _ => closed) (fun _ _ => cut) (fun _ _ => gram) (fun _ _ => norm.2)
  apply verify.trans
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro p pp
  obtain ⟨positive,maxP,wp,amp⟩ := members p pp
  have pr : 0 < (p:ℝ) := by exact_mod_cast positive
  have max0 : 0 ≤ M := pr.le.trans maxP
  have pay : (p:ℝ)*E ≤ H*(M*E/W) := by
    calc
      _ ≤ M*E := mul_le_mul_of_nonneg_right maxP norm.1
      _ = W*(M*E/W) := by field_simp [size.1.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right size.2 (div_nonneg (mul_nonneg max0 norm.1) size.1.le)
  have ratio : E ≤ H*(M*E/W)*(p:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ pr]
    exact (mul_comm E _).le.trans pay
  have term : 2*(n:ℝ)/(q*p:ℕ)*(1/G) = H*(1/G)*(p:ℝ)⁻¹ := by
    dsimp [H]; push_cast; ring
  rw [term]
  apply (mul_le_mul_of_nonneg_left (add_le_add_right ratio _) wp).trans
  calc
    _ = w p*(H*((1/G+M*E/W)*(p:ℝ)⁻¹)) := by ring
    _ ≤ A*(H*((1/G+M*E/W)*(p:ℝ)⁻¹)) := mul_le_mul_of_nonneg_right amp
      (mul_nonneg hp (mul_nonneg (add_nonneg (one_div_nonneg.mpr gram.1.le)
        (div_nonneg (mul_nonneg max0 norm.1) size.1.le)) (inv_nonneg.mpr pr.le)))
    _ = _ := by ring

theorem harmonicSubset (P : Finset ℕ) (a b : ℝ) (ab : a ≤ b)
    (members : ∀ p ∈ P, p.Prime ∧ a ≤ p ∧ (p:ℝ)<b) :
    (∑ p ∈ P, (p:ℝ)⁻¹) ≤ LegendreInputs.Hleft b - LegendreInputs.Hleft a := by
  have inside : LegendreInputs.primesLT a ⊆ LegendreInputs.primesLT b := by
    intro p hp
    obtain ⟨hi,pr⟩ := Nat.mem_primesBelow.mp hp
    exact Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr ((Nat.lt_ceil.mp hi).trans_le ab),pr⟩
  have between : P ⊆ LegendreInputs.primesLT b \ LegendreInputs.primesLT a := by
    intro p hp
    obtain ⟨pr,lo,hi⟩ := members p hp
    exact mem_sdiff.mpr ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr hi,pr⟩,
      fun e => lo.not_gt (Nat.lt_ceil.mp (Nat.mem_primesBelow.mp e).1)⟩
  have cap := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p:ℝ)⁻¹) between
    (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))
  rw [sum_sdiff_eq_sub inside] at cap
  exact cap

#print axioms stripHarmonic
#print axioms harmonicSubset
end
end LegendreP2.Proofs.H28

/-! S7 §IV. Add marked-prime bins before paying the Mertens errors.
The error at an interior bin boundary is multiplied by the change of
its coefficient, including decreasing parts of a singleton discount. -/
namespace LegendreP2.Proofs.H28
open Finset
noncomputable section

theorem markedAbel (h : LegendreInputs.PrimeEstimates) (n : ℕ) (L ell : ℝ)
    (x w err logUp : ℕ → ℝ) (lp : 0 < L) (ep : L ≤ ell)
    (knots : ∀ j ≤ n+1, 0 < x j ∧ 11 ≤ x j*L ∧ 1/(x j*L)^3 ≤ err j)
    (bins : ∀ j ∈ range (n+1), 0 ≤ w j ∧ Real.log (x (j+1)/x j) ≤ logUp j) :
    (∑ j ∈ range (n+1), w j*(LegendreInputs.Hleft (Real.exp (x (j+1)*ell))-
      LegendreInputs.Hleft (Real.exp (x j*ell)))) ≤
      (∑ j ∈ range (n+1), w j*logUp j) + |w 0| * err 0 + |w n| * err (n+1) +
        ∑ j ∈ range n, |w (j+1)-w j| * err (j+1) := by
  let t (j : ℕ) := Real.exp (x j*ell)
  have ellPos := lp.trans_le ep
  have certify (j : ℕ) (hj : j ≤ n+1) :
      |LegendreP2.Hleft (t j)-Real.log (Real.log (t j))-LegendreP2.mertensConstant| ≤ err j := by
    obtain ⟨xp,ll,budget⟩ := knots j hj
    have low := mul_le_mul_of_nonneg_left ep xp.le
    have raw := h.h11 _ (Real.exp_le_exp.mpr (ll.trans low))
    rw [G03.error_eq] at raw
    simp only [Real.log_exp] at raw
    have cmp := one_div_le_one_div_of_le (pow_pos (mul_pos xp lp) 3)
      (pow_le_pow_left₀ (mul_pos xp lp).le low 3)
    change |LegendreP2.Hleft (Real.exp (x j*ell))-Real.log (Real.log (Real.exp (x j*ell)))-_| ≤ _
    rw [Real.log_exp]
    exact raw.trans (cmp.trans budget)
  have telescope := (le_abs_self _).trans (LegendreP2.Primes.abel_steps n t w err certify)
  let delta (j : ℕ) := Real.log (Real.log (t (j+1)))-Real.log (Real.log (t j))
  have logCap (j : ℕ) (hj : j ∈ range (n+1)) : delta j ≤ logUp j := by
    have jle := Nat.le_of_lt (mem_range.mp hj)
    have suc := Nat.succ_le_of_lt (mem_range.mp hj)
    have xp := (knots j jle).1
    have yp := (knots (j+1) suc).1
    unfold delta t
    rw [Real.log_exp,Real.log_exp,Real.log_mul yp.ne' ellPos.ne',Real.log_mul xp.ne' ellPos.ne',
      add_sub_add_right_eq_sub,← Real.log_div yp.ne' xp.ne']
    exact (bins j hj).2
  have cap := sum_le_sum (s := range (n+1)) (fun j hj =>
    mul_le_mul_of_nonneg_left (logCap j hj) (bins j hj).1)
  simp only [mul_sub,sum_sub_distrib] at telescope
  simp only [G03.Hleft_eq]
  change (∑ j ∈ range (n+1), w j*(LegendreP2.Hleft (t (j+1))-LegendreP2.Hleft (t j))) ≤ _
  simp only [mul_sub,sum_sub_distrib]
  simp only [delta,mul_sub,sum_sub_distrib] at cap
  linarith only [telescope,cap]

#print axioms markedAbel
end
end LegendreP2.Proofs.H28

/-! S7 §IV. Join adjacent prime bins and pay the Mertens boundary error
once at each change in the actual coefficient. -/
namespace LegendreP2.Proofs.H28
open Finset
noncomputable section

private theorem splitIndexed (P : Finset ℕ) (x f : ℕ → ℝ) (a : ℕ → ℚ)
    (n : ℕ) (sorted : ∀ i ≤ n, ∀ j ≤ n, i ≤ j → a i ≤ a j) :
    (∑ p ∈ betweenMarks P x (a 0) (a n), f p) =
      ∑ i ∈ range n, ∑ p ∈ betweenMarks P x (a i) (a (i+1)), f p := by
  induction n with
  | zero =>
    have empty : betweenMarks P x (a 0) (a 0) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact (mem_filter.mp hp).2.2.not_ge (mem_filter.mp hp).2.1
    simp [empty]
  | succ n ih =>
    have earlier (i : ℕ) (hi : i ≤ n) (j : ℕ) (hj : j ≤ n) (h : i ≤ j) :=
      sorted i (hi.trans (Nat.le_succ n)) j (hj.trans (Nat.le_succ n)) h
    rw [between_split P x f (a 0) (a n) (a (n+1)) (earlier _ (Nat.zero_le n) _ le_rfl (Nat.zero_le n))
      (sorted n (Nat.le_succ n) (n+1) le_rfl (Nat.le_succ n)),ih earlier,sum_range_succ]

def joinedFee (n : ℕ) (w err ratio : ℕ → ℚ) : ℚ :=
  (∑ j ∈ range (n+1), w j*ratio j) + |w 0| * err 0 + |w n| * err (n+1) +
    ∑ j ∈ range n, |w (j+1)-w j| * err (j+1)

theorem joinedPrimeBands (h : LegendreInputs.PrimeEstimates) (n : ℕ) (P : Finset ℕ)
    (x f : ℕ → ℝ) (a w err ratio : ℕ → ℚ) (B L ell : ℝ)
    (positive : 0 ≤ B) (left : 0 < L ∧ L ≤ ell)
    (order : ∀ i ≤ n+1, ∀ j ≤ n+1, i ≤ j → a i ≤ a j)
    (cover : ∀ p ∈ P, (a 0:ℝ) ≤ x p ∧ x p < (a (n+1):ℝ))
    (knots : ∀ j ≤ n+1, 0 < (a j:ℝ) ∧ 11 ≤ a j*L ∧ 1/((a j:ℝ)*L)^3 ≤ err j)
    (coeffs : ∀ j ∈ range (n+1), 0 ≤ (w j:ℝ) ∧ Real.log ((a (j+1):ℝ)/a j) ≤ ratio j)
    (parts : ∀ j ∈ range (n+1), (∑ p ∈ betweenMarks P x (a j) (a (j+1)), f p) ≤
      B*((w j:ℝ)*(LegendreInputs.Hleft (Real.exp (a (j+1)*ell))-
        LegendreInputs.Hleft (Real.exp (a j*ell))))) :
    (∑ p ∈ P, f p) ≤ B*(joinedFee n w err ratio:ℝ) := by
  have full : betweenMarks P x (a 0) (a (n+1)) = P := by
    ext p
    exact ⟨fun hp => (mem_filter.mp hp).1,fun hp => mem_filter.mpr ⟨hp,cover p hp⟩⟩
  have join := splitIndexed P x f a (n+1) order
  rw [full] at join
  rw [join]
  apply (sum_le_sum parts).trans
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ positive
  have cap := markedAbel h n L ell (fun j => (a j:ℝ)) (fun j => (w j:ℝ))
    (fun j => (err j:ℝ)) (fun j => (ratio j:ℝ)) left.1 left.2 knots coeffs
  simpa only [joinedFee,Rat.cast_add,Rat.cast_sub,Rat.cast_sum,Rat.cast_mul,Rat.cast_abs] using cap

#print axioms joinedPrimeBands
end
end LegendreP2.Proofs.H28

/-! S7 §IV. Keep the cutoff C after dividing an index by its marked
prime. This preserves the forbidden-prime subtraction in G13. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton Finset
noncomputable section

theorem restrictedMarkedGram (R C : ℝ) (p : ℕ) (hp : p.Prime) (hR : 1 < R) :
    |selbergCoeff (gramSupport R C) p| * gram (gramSupport R C) ≤
      (p:ℝ)/((p:ℝ)-1)*gram (gramSupport (R/p) C) := by
  classical
  let S := gramSupport R C
  let T := S.filter (p ∣ ·)
  let B := gramSupport (R/p) C
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have p1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have gp : 0 < gram S := by
    apply sum_pos' (fun _ _ => by positivity)
    refine ⟨1,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr (by simpa using hR)),
      by decide,squarefree_one,?_⟩,by simp⟩
    simp
  have divisor (d : ℕ) (hd : d ∈ T) : d/p ∈ B ∧
      (d.totient:ℝ) = ((p:ℝ)-1)*(d/p).totient := by
    obtain ⟨sd,div⟩ := mem_filter.mp hd
    obtain ⟨rg,hd0,sq,cut⟩ := mem_filter.mp sd
    have product := Nat.mul_div_cancel' div
    have eq : (p:ℝ)*(d/p:ℕ) = d := by exact_mod_cast product
    have small : ((d/p:ℕ):ℝ)<R/p := (lt_div_iff₀ pp).mpr (by
      rw [mul_comm,eq]; exact Nat.lt_ceil.mp (mem_range.mp rg))
    have dd := Nat.div_dvd_of_dvd div
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr small),
      Nat.div_pos (Nat.le_of_dvd hd0 div) hp.pos,sq.squarefree_of_dvd dd,
      fun a ha => cut a (Nat.primeFactors_mono dd hd0.ne' ha)⟩,?_⟩
    have cop := Nat.coprime_of_squarefree_mul (product.symm ▸ sq)
    conv_lhs => rw [← product,Nat.totient_mul cop,Nat.totient_prime hp]
    push_cast [Nat.cast_sub hp.one_le]
    rfl
  have sumcap : (∑ d ∈ T, (d.totient:ℝ)⁻¹) ≤ gram B / ((p:ℝ)-1) := by
    calc
      _ = (∑ d ∈ T, ((d/p).totient:ℝ)⁻¹)/((p:ℝ)-1) := by
        rw [sum_div]
        apply sum_congr rfl
        intro d hd
        rw [(divisor d hd).2,mul_inv_rev,div_eq_mul_inv]
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr p1.le)
        apply sum_le_sum_of_injOn (fun d => d/p)
        · intro i hi j hj same
          exact (Nat.mul_div_cancel' (mem_filter.mp hi).2).symm.trans
            ((congrArg (p*·) same).trans (Nat.mul_div_cancel' (mem_filter.mp hj).2))
        · exact image_subset_iff.mpr (fun d hd => (divisor d hd).1)
        · intro _ _; exact le_rfl
        · intros; positivity
  have mu {d : ℕ} (sd : Squarefree d) : |(ArithmeticFunction.moebius d:ℝ)| = 1 := by
    rw [← Int.cast_abs,ArithmeticFunction.abs_moebius_eq_one_of_squarefree sd,Int.cast_one]
  change |selbergCoeff S p| * gram S ≤ _
  rw [selbergCoeff,abs_mul,abs_of_pos pp,mul_assoc]
  calc
    _ ≤ (p:ℝ)*((∑ d ∈ T, |(ArithmeticFunction.moebius (d/p):ℝ)*ArithmeticFunction.moebius d /
        (gram S*d.totient)|)*gram S) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) gp.le) pp.le
    _ = (p:ℝ)*∑ d ∈ T, (d.totient:ℝ)⁻¹ := by
      rw [sum_mul]
      congr 1
      apply sum_congr rfl
      intro d hd
      obtain ⟨ins,div⟩ := mem_filter.mp hd
      obtain ⟨_,hd0,sq,_⟩ := mem_filter.mp ins
      have ph : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd0
      rw [abs_div,abs_mul,mu sq,mu (sq.squarefree_of_dvd (Nat.div_dvd_of_dvd div)),
        abs_of_pos (mul_pos gp ph),one_mul]
      field_simp
    _ ≤ _ := by simpa [B,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using
        mul_le_mul_of_nonneg_left sumcap pp.le

#print axioms restrictedMarkedGram
end
end LegendreP2.Proofs.H28

/-! S7 §IV. A lower bound for the Gram mass removed by a forbidden
prime. Below C² this gives an upper bound for the marked numerator. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreInputs Finset MeasureTheory intervalIntegral
noncomputable section

private def prohibited (a b : ℝ) : Finset ℕ :=
  LegendreInputs.primesLT (Real.exp b) \ LegendreInputs.primesLT (Real.exp a)

private theorem mem_prohibited {a b : ℝ} {p : ℕ} :
    p ∈ prohibited a b ↔ p.Prime ∧ Real.exp a ≤ p ∧ (p:ℝ) < Real.exp b := by
  simp only [prohibited,mem_sdiff,LegendreInputs.primesLT,Nat.mem_primesBelow,Nat.lt_ceil]
  constructor
  · rintro ⟨⟨lt,pr⟩,out⟩
    exact ⟨pr,le_of_not_gt (fun small => out ⟨small,pr⟩),lt⟩
  · rintro ⟨pr,lo,hi⟩
    exact ⟨⟨hi,pr⟩,fun hp => lo.not_gt hp.1⟩

private def primeLayer (p : ℕ) (x : ℝ) : ℝ := if Real.log p < x then (p:ℝ)⁻¹ else 0

private theorem layerIntegrable (p : ℕ) (a b : ℝ) : IntervalIntegrable (primeLayer p) volume a b := by
  rw [intervalIntegrable_iff]
  change IntegrableOn (Set.indicator (Set.Ioi (Real.log p)) (fun _ : ℝ => (p:ℝ)⁻¹)) _ _
  rw [integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet]
  exact (intervalIntegrable_iff.mp (intervalIntegrable_const (μ := volume) (c := (p:ℝ)⁻¹)
    (a := a) (b := b))).mono_set Set.inter_subset_right

private theorem layerIntegral (p : ℕ) {a b : ℝ} (l : a ≤ Real.log p) (r : Real.log p ≤ b) :
    ∫ t in a..b, primeLayer p t = (b-Real.log p)*(p:ℝ)⁻¹ := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (layerIntegrable p a (Real.log p))
    (layerIntegrable p (Real.log p) b)]
  have left : (∫ t in a..Real.log p, primeLayer p t) = ∫ _ in a..Real.log p, (0:ℝ) :=
    intervalIntegral.integral_congr_Ioo_of_le l (fun _ ht => if_neg ht.2.not_gt)
  have right : (∫ t in Real.log p..b, primeLayer p t) = ∫ _ in Real.log p..b, (p:ℝ)⁻¹ :=
    intervalIntegral.integral_congr_Ioo_of_le r (fun _ ht => if_pos ht.1)
  rw [left,right]
  simp

theorem forbiddenGramLoss (h : PrimeEstimates) (a b : ℝ) (tier : 23 ≤ a) (order : a ≤ b) :
    b*(Real.log b-Real.log a)-(b-a)-(b-a)*(0.42/a^3) ≤
      ∑ p ∈ prohibited a b, (b-Real.log p)*(p:ℝ)⁻¹ := by
  let S := prohibited a b
  have axis {p : ℕ} (hp : p ∈ S) : a ≤ Real.log p ∧ Real.log p ≤ b := by
    obtain ⟨pr,l,u⟩ := mem_prohibited.mp hp
    have pp : 0 < (p:ℝ) := by exact_mod_cast pr.pos
    exact ⟨(Real.le_log_iff_exp_le pp).mpr l,((Real.log_lt_iff_lt_exp pp).mpr u).le⟩
  have lower (t : ℝ) (ht : t ∈ Set.Icc a b) :
      Real.log t-Real.log a-0.42/a^3 ≤ ∑ p ∈ S, primeLayer p t := by
    have filt : S.filter (fun p : ℕ => Real.log p < t) = prohibited a t := by
      ext p
      rw [mem_filter,mem_prohibited,mem_prohibited]
      constructor
      · rintro ⟨⟨pr,l,_⟩,small⟩
        exact ⟨pr,l,(Real.log_lt_iff_lt_exp (by exact_mod_cast pr.pos)).mp small⟩
      · rintro ⟨pr,l,small⟩
        exact ⟨⟨pr,l,small.trans_le (Real.exp_le_exp.mpr ht.2)⟩,
          (Real.log_lt_iff_lt_exp (by exact_mod_cast pr.pos)).mpr small⟩
    have subset : LegendreInputs.primesLT (Real.exp a) ⊆ LegendreInputs.primesLT (Real.exp t) := by
      intro p hp
      obtain ⟨u,pr⟩ := Nat.mem_primesBelow.mp hp
      exact Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr ((Nat.lt_ceil.mp u).trans_le
        (Real.exp_le_exp.mpr ht.1)),pr⟩
    rw [show (∑ p ∈ S, primeLayer p t) = ∑ p ∈ S.filter (fun p : ℕ => Real.log p<t), (p:ℝ)⁻¹ by
      simp [sum_filter,primeLayer],filt,prohibited,sum_sdiff_eq_sub subset]
    change _ ≤ LegendreInputs.Hleft (Real.exp t)-LegendreInputs.Hleft (Real.exp a)
    have A := h.h23 _ (Real.exp_le_exp.mpr tier)
    have T := h.h23 _ (Real.exp_le_exp.mpr (tier.trans ht.1))
    simp only [center,Real.log_exp] at A T
    have al : 0 < a := by linarith only [tier]
    have cmp := div_le_div_of_nonneg_left (by norm_num : 0 ≤ (21/100:ℝ))
      (pow_pos al 3) (pow_le_pow_left₀ al.le ht.1 3)
    linarith only [(abs_le.mp A).2,(abs_le.mp T).1,cmp,
      show (0.42:ℝ)/a^3=2*((21/100)/a^3) by ring]
  have si : IntervalIntegrable (fun t => ∑ p ∈ S, primeLayer p t) volume a b := by
    rw [show (fun t => ∑ p ∈ S, primeLayer p t) = ∑ p ∈ S, primeLayer p from
      funext fun t => (Finset.sum_apply t S primeLayer).symm]
    exact IntervalIntegrable.sum S (fun p _ => layerIntegrable p a b)
  have bound := intervalIntegral.integral_mono_on order
    ((intervalIntegrable_log'.sub intervalIntegrable_const).sub intervalIntegrable_const) si lower
  rw [intervalIntegral.integral_finsetSum (fun p _ => layerIntegrable p a b)] at bound
  rw [sum_congr rfl (fun p hp => layerIntegral p (axis hp).1 (axis hp).2)] at bound
  rw [intervalIntegral.integral_sub (intervalIntegrable_log'.sub intervalIntegrable_const) intervalIntegrable_const,
    intervalIntegral.integral_sub intervalIntegrable_log' intervalIntegrable_const,integral_log] at bound
  simp only [intervalIntegral.integral_const,smul_eq_mul] at bound
  linarith only [bound]

theorem restrictedGram_upper (h : PrimeEstimates) (sq : SelbergAPI) (a b : ℝ)
    (tier : 23 ≤ a) (order : a ≤ b) (short : b ≤ 2*a) :
    gram (gramSupport (Real.exp b) (Real.exp a)) ≤
      b+1.48-(b*(Real.log b-Real.log a)-(b-a)-(b-a)*(0.42/a^3)) := by
  have ca : 1 < Real.exp a := Real.one_lt_exp_iff.mpr (by linarith only [tier])
  have rb : Real.exp b ≤ (Real.exp a)^2 :=
    (Real.exp_le_exp.mpr short).trans_eq (by rw [two_mul,Real.exp_add,pow_two])
  have exactG := G13.restricted_gram_exact (Real.exp b) (Real.exp a) ca rb
  have sets : (range ⌈Real.exp b⌉₊).filter (fun p : ℕ => p.Prime ∧ Real.exp a ≤ (p:ℝ)) =
      prohibited a b := by
    ext p
    simp only [mem_filter,mem_range,Nat.lt_ceil,mem_prohibited]
    tauto
  rw [sets] at exactG
  have per (p : ℕ) (hp : p ∈ prohibited a b) :
      (b-Real.log p)*(p:ℝ)⁻¹ ≤ gram (gramSupport (Real.exp b/p) (Real.exp b/p))/((p:ℝ)-1) := by
    obtain ⟨pr,_,hi⟩ := mem_prohibited.mp hp
    have pp : 0 < (p:ℝ) := by exact_mod_cast pr.pos
    have p1 : 1 < (p:ℝ) := by exact_mod_cast pr.one_lt
    have base := (sq.full (Real.exp b/p) ((one_le_div pp).mpr hi.le)).1
    rw [Real.log_div (Real.exp_pos _).ne' pp.ne',Real.log_exp] at base
    have num : 0 ≤ b-Real.log p := sub_nonneg.mpr ((Real.log_lt_iff_lt_exp pp).mpr hi).le
    rw [← div_eq_mul_inv]
    apply (div_le_div_of_nonneg_left num (sub_pos.mpr p1) (by linarith : (p:ℝ)-1 ≤ p)).trans
    exact div_le_div_of_nonneg_right base (sub_nonneg.mpr p1.le)
  have loss := (forbiddenGramLoss h a b tier order).trans (sum_le_sum per)
  have total := (sq.full (Real.exp b) (ca.le.trans (Real.exp_le_exp.mpr order))).2.1
  rw [Real.log_exp] at total
  linarith only [exactG,loss,total]

#print axioms restrictedGram_upper
end
end LegendreP2.Proofs.H28

/-! S7 §IV. Improve the primary singleton discount on a complete mark
bin by subtracting the Gram mass from its forbidden large prime. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 LegendreP2.Interval
noncomputable section

private theorem areaMono {c y b : ℝ} (cp : 0 < c) (cy : c ≤ y) (yb : y ≤ b) :
    y*(Real.log y-Real.log c)-(y-c) ≤ b*(Real.log b-Real.log c)-(b-c) := by
  have yp := cp.trans_le cy
  have bp := yp.trans_le yb
  have add := Real.one_sub_inv_le_log_of_pos (div_pos bp yp)
  rw [Real.log_div bp.ne' yp.ne',inv_div] at add
  have advance := mul_le_mul_of_nonneg_left add bp.le
  have eq : b*(1-y/b) = b-y := by field_simp
  rw [eq] at advance
  nlinarith only [advance,mul_nonneg (sub_nonneg.mpr yb)
    (sub_nonneg.mpr (Real.log_le_log cp cy))]

/-- Uniform lower bound for the normalized loss. The bin's top mark
sets the shortest residual radius, and the bottom bounds its error. -/
theorem restrictedNumerator (h : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    {c y z b ell L t loss : ℝ} (ep : 0 < L) (lo : L ≤ ell) (cp : 0 < c)
    (tier : 23 ≤ c*L) (ys : c ≤ y) (lb : y ≤ b) (ub : b ≤ z)
    (small : z ≤ 2*c) (loglb : t ≤ Real.log (y/c))
    (fee : loss ≤ y*t-(y-c)-(z-c)*(0.42/(c*L)^3)) :
    gram (gramSupport (Real.exp (b*ell)) (Real.exp (c*ell))) ≤
      b*ell+1.48-loss*ell := by
  have ee := ep.trans_le lo
  have cc := mul_pos cp ee
  have yy := mul_pos (cp.trans_le ys) ee
  have bb := mul_pos (cp.trans_le (ys.trans lb)) ee
  have ca := mul_le_mul_of_nonneg_left lo cp.le
  have cap := restrictedGram_upper h sq (c*ell) (b*ell) (tier.trans ca)
    (mul_le_mul_of_nonneg_right (ys.trans lb) ee.le)
    ((mul_le_mul_of_nonneg_right (ub.trans small) ee.le).trans_eq (by ring))
  have area := areaMono cc (mul_le_mul_of_nonneg_right ys ee.le) (mul_le_mul_of_nonneg_right lb ee.le)
  have logs : t ≤ Real.log (y*ell)-Real.log (c*ell) := by
    rw [Real.log_mul (cp.trans_le ys).ne' ee.ne',Real.log_mul cp.ne' ee.ne',
      add_sub_add_right_eq_sub,← Real.log_div (cp.trans_le ys).ne' cp.ne']
    exact loglb
  have eps := div_le_div_of_nonneg_left (by norm_num : 0 ≤ (0.42:ℝ))
    (pow_pos (mul_pos cp ep) 3) (pow_le_pow_left₀ (mul_pos cp ep).le ca 3)
  have err := mul_le_mul (sub_le_sub_right (mul_le_mul_of_nonneg_right ub ee.le) (c*ell)) eps
    (div_nonneg (by norm_num) (pow_nonneg cc.le 3))
    (sub_nonneg.mpr (mul_le_mul_of_nonneg_right ((ys.trans lb).trans ub) ee.le))
  nlinarith only [cap,area,mul_le_mul_of_nonneg_left logs yy.le,err,mul_le_mul_of_nonneg_right fee ee.le]

theorem markedDiscountWithLoss {R C ell rad gain d loss : ℝ} {p : ℕ}
    (hp : p.Prime) (r0 : 1<R) (low : 176 ≤ ell) (high : rad*ell ≤ 68)
    (g : 0 < rad+gain) (shift : 1.481 ≤ (gain+d)*ell) (nonneg : 0 ≤ loss)
    (G : (rad+gain)*ell ≤ gram (gramSupport R C)) (initial : 0.07*ell ≤ Real.log p)
    (small : gram (gramSupport (R/p) C) ≤ rad*ell-Real.log p+1.48-loss*ell) :
    Real.log p/ell-(d-loss) ≤ (rad+gain)*(1+selbergCoeff (gramSupport R C) p) := by
  let w := selbergCoeff (gramSupport R C) p
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have big : (100001:ℝ) ≤ p :=
    ((by interval_cert 28 16 : (100001:ℝ)<Real.exp 12).le.trans
      (Real.exp_le_exp.mpr (by linarith only [low,initial]))).trans_eq (Real.exp_log pp)
  have factor : (p:ℝ)/(p-1) ≤ 1.00001 := by
    rw [div_le_iff₀ (by linarith only [big] : 0<(p:ℝ)-1)]; linarith only [big]
  have weight := (mul_le_mul_of_nonneg_left G (abs_nonneg w)).trans
    ((restrictedMarkedGram R C p hp r0).trans (mul_le_mul factor small
      (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)))
  have ee : 0 < ell := by linarith only [low]
  have neg := mul_le_mul_of_nonneg_right (neg_le_abs w) (mul_nonneg g.le ee.le)
  rw [sub_le_iff_le_add,div_le_iff₀ ee]
  nlinarith only [neg,weight,high,initial,low,shift,mul_nonneg nonneg ee.le]

#print axioms restrictedNumerator
#print axioms markedDiscountWithLoss
end
end LegendreP2.Proofs.H28

/-! S7 §IV. A secondary restricted square whose radius may exceed the
outer prime. Its prime-factor cutoff is checked separately. The fixed
logarithms of its two cutoffs are independent of the outer window. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 LegendreP2.Interval Finset
noncomputable section

structure SecondaryReceipt where
  radiusLog : ℚ
  cutLog : ℚ
  gram : ℚ
  bound : ℕ
  witness : GramWitness

def SecondaryReceipt.check (s : SecondaryReceipt) : Prop :=
  0 < s.radiusLog ∧ 0 < s.gram ∧
    restrictedSlabOK s.radiusLog s.cutLog 1 1 (s.gram-s.radiusLog) s.witness ∧
    (expPoint 16 s.radiusLog).hi ≤ s.bound
instance (s : SecondaryReceipt) : Decidable s.check := by
  unfold SecondaryReceipt.check; infer_instance

theorem secondaryReceipt_sound (h : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (s : SecondaryReceipt) (ok : s.check) (q : ℕ) (qcut : Real.exp s.cutLog ≤ q) :
    let S := gramSupport (Real.exp s.radiusLog) (Real.exp s.cutLog)
    divClosed S ∧ (∀ d ∈ S, ∀ p ∈ d.primeFactors, (p:ℝ)<q) ∧
      (0 < (s.gram:ℝ) ∧ (s.gram:ℝ) ≤ gram S) ∧
      (∑ m ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) m|) ≤ (s.bound:ℝ)^2 := by
  obtain ⟨r0,g0,wit,rup⟩ := ok
  let S := gramSupport (Real.exp s.radiusLog) (Real.exp s.cutLog)
  have closed : divClosed S := G12.support_divClosed (Real.one_lt_exp_iff.mpr (Rat.cast_pos.mpr r0))
  have g := restrictedSlab_lower h sq _ _ _ _ _ _ wit 1 (by norm_num) (by norm_num)
  simp only [one_mul,mul_one,Rat.cast_sub,add_sub_cancel] at g
  have gramLo : (s.gram:ℝ) ≤ gram S := by convert g using 1 <;> ring
  have rcap := (expPoint_sound 16 s.radiusLog).2.trans (Rat.cast_le.mpr rup)
  rw [Rat.cast_natCast] at rcap
  have count : S.card ≤ s.bound := by
    have rc := (card_le_card (filter_subset _ _) : S.card ≤ (range ⌈Real.exp s.radiusLog⌉₊).card)
    rw [card_range] at rc
    exact rc.trans (Nat.ceil_le.mpr rcap)
  refine ⟨closed,fun d hd p hp => ((mem_filter.mp hd).2.2.2 p hp).trans_le qcut,
    ⟨Rat.cast_pos.mpr g0,gramLo⟩,?_⟩
  exact (lcmAbs_le_card_sq sq S closed).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg S.card) (by exact_mod_cast count) 2)

#print axioms secondaryReceipt_sound
end
end LegendreP2.Proofs.H28

/-! S7 §IV. A fixed secondary square on genuine qp windows, with both
Greaves branches priced on a partition of the marked-prime exponents. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 LegendreP2.Interval Finset
noncomputable section

structure MarkGrid where
  lo : ℚ
  hi : ℚ
  L : ℚ
  U : ℚ
  quad : ℚ
  v : ℚ
  floor : ℚ
  shift : ℚ
  slope : ℚ
  m : ℚ
  N : ℕ
  g : ℚ
  minWidth : ℕ

def MarkGrid.weight (d : MarkGrid) (a : ℚ) (t : MarkTile) :=
  clippedMarkPrice a t.hi t.quadPoint t.linePoint d.quad d.v d.m d.shift
def MarkGrid.fee (d : MarkGrid) (a : ℚ) (t : MarkTile) :=
  d.U*(d.weight a t * recipPrice a t.hi d.L t.logRatio *
    (1/d.g + (t.maxPrime:ℚ)*(d.N:ℚ)^2/d.minWidth))
def MarkGrid.tile (d : MarkGrid) (a : ℚ) (t : MarkTile) : Prop :=
  0 < a ∧ a ≤ t.hi ∧ 11 ≤ a*d.L ∧ t.hi/a ≤ (expPoint 12 t.logRatio).lo ∧
    (expPoint 16 (t.hi*d.U)).hi ≤ (t.maxPrime:ℚ)
instance (d : MarkGrid) (a : ℚ) (t : MarkTile) : Decidable (d.tile a t) := by
  unfold MarkGrid.tile; infer_instance

/-- Price all the bins for a set of real marked primes. The outer square
may use a restricted support; the inner square has strict radius N. -/
theorem gridPrice (h : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (r : BandRow) (n q : ℕ) (d : MarkGrid) (tiles : List MarkTile)
    (hn : 0 < n) (hq : 0 < q) (large : 1 < d.N) (limit : d.N ≤ q) (hard : r.delta=0)
    (ell : ℝ) (P : Finset ℕ) (coeff raw : ℕ → ℝ) (K : ℝ)
    (row : 0 < d.L ∧ (d.L:ℝ) ≤ ell ∧ ell ≤ d.U)
    (size : 0 < d.minWidth ∧ (d.minWidth:ℝ) ≤ 2*(n:ℝ)/q)
    (gram : 0 < d.g ∧ (d.g:ℝ) ≤ Skeleton.gram (gramSupport d.N d.N))
    (shape : 0 ≤ d.m ∧ d.quad ≤ d.m ∧ d.m*d.slope^2 ≤ d.floor ∧ (d.floor:ℝ) ≤ K)
    (marks : ∀ p ∈ P, let x := Real.log p / ell
      p.Prime ∧ (d.lo:ℝ) ≤ x ∧ x < d.hi ∧ (d.shift:ℝ) ≤ x ∧
      x-d.shift ≤ d.slope*coeff p ∧ raw p ≤ d.quad*x^2 ∧ raw p ≤ x-d.v)
    (ck : meshCheck d.tile d.lo d.hi tiles = true) :
    (∑ p ∈ P, max 0 (raw p-K*(coeff p)^2) *
      quotientTotal r n (q*p) (fun b => siftIndicator b q)) ≤
      (2*(n:ℝ)/q)/ell * (meshPrice d.fee d.lo tiles:ℝ) := by
  let x (p : ℕ) := Real.log p/ell
  let w (p : ℕ) := max 0 (raw p-K*(coeff p)^2)
  let f (p : ℕ) := w p*quotientTotal r n (q*p) (fun b => siftIndicator b q)
  let H := 2*(n:ℝ)/q
  have ep := (Rat.cast_pos.mpr row.1 : 0 < (d.L:ℝ)).trans_le row.2.1
  have h0 : 0 ≤ H := by dsimp [H]; positivity
  have full : betweenMarks P x d.lo d.hi = P := by
    ext p
    exact ⟨fun h => (mem_filter.mp h).1,fun h => mem_filter.mpr ⟨h,(marks p h).2.1,(marks p h).2.2.1⟩⟩
  change (∑ p ∈ P, f p) ≤ _
  rw [← full] 
  apply meshPrice_sound d.tile P x f (H/ell) d.fee _ d.lo d.hi tiles ck
  intro a t ok
  let B := betweenMarks P x a t.hi
  let A := d.weight a t
  let R := recipPrice a t.hi d.L t.logRatio
  have members (p : ℕ) (pp : p ∈ B) : p.Prime ∧ (a:ℝ) ≤ x p ∧ x p < t.hi :=
    ⟨(marks p (mem_filter.mp pp).1).1,(mem_filter.mp pp).2⟩
  have rates := reciprocalBand h a t.hi d.L t.logRatio ⟨ok.1,ok.2.1,row.1,ok.2.2.1,ok.2.2.2.1⟩
    ell row.2.1 B (by
      intro p pp
      obtain ⟨pr,l,r⟩ := members p pp
      have pos : 0 < (p:ℝ) := by exact_mod_cast pr.pos
      exact ⟨pr,(Real.le_log_iff_exp_le pos).mp ((le_div_iff₀ ep).mp l),
        (Real.log_lt_iff_lt_exp pos).mp ((div_lt_iff₀ ep).mp r)⟩)
  have upperP : Real.exp (t.hi*ell) ≤ (t.maxPrime:ℝ) := by
    have top := (Rat.cast_le (K := ℝ)).mpr ok.2.2.2.2
    have upper := (expPoint_sound 16 (t.hi*d.U)).2.trans top
    push_cast at upper
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left row.2.2
      (Rat.cast_nonneg.mpr (ok.1.le.trans ok.2.1)))).trans upper
  have pn : 0 ≤ (R:ℝ) := (sum_nonneg fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p)).trans rates.1
  have an : 0 ≤ (A:ℝ) := by
    apply Rat.cast_nonneg.mpr
    exact le_max_left _ _
  have inn (p : ℕ) (pp : p ∈ B) : 0 < p ∧ 0 ≤ w p ∧ w p ≤ (A:ℝ) := by
    obtain ⟨prime,l,u⟩ := members p pp
    obtain ⟨_,_,_,shift,disc,quad,line⟩ := marks p (mem_filter.mp pp).1
    exact ⟨prime.pos,le_max_left _ _,clippedMarkPrice_sound a t.hi t.quadPoint t.linePoint
      d.quad d.v d.m d.shift d.slope d.floor shape.1 shape.2.1 shape.2.2.1
      (x p) (coeff p) (raw p) K l u.le shift disc shape.2.2.2 ⟨quad,line⟩⟩
  have paid := stripPrice sq r n q d.N B w d.g ((d.N:ℝ)^2) A t.maxPrime d.minWidth R
    hn hq large limit hard ⟨Rat.cast_pos.mpr gram.1,gram.2⟩
    ⟨sq_nonneg _,fullCardMoment sq d.N large⟩ an (Nat.cast_nonneg _)
    ⟨by exact_mod_cast size.1,size.2⟩ inn ⟨rates.1,rates.2.trans (mul_le_mul_of_nonneg_right upperP pn)⟩
  have multiplier : 0 ≤ (A:ℝ)*R*(1/(d.g:ℝ)+(t.maxPrime:ℝ)*(d.N:ℝ)^2/d.minWidth) := by
    have gp : 0 < (d.g:ℝ) := Rat.cast_pos.mpr gram.1
    positivity
  apply paid.trans
  unfold MarkGrid.fee
  push_cast
  have grow := mul_le_mul_of_nonneg_right row.2.2 multiplier
  calc
    _ = (H/ell)*(ell*((A:ℝ)*R*(1/(d.g:ℝ)+(t.maxPrime:ℝ)*(d.N:ℝ)^2/d.minWidth))) := by
      dsimp [H]
      field_simp [ep.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left grow (div_nonneg h0 ep.le)

#print axioms gridPrice
end
end LegendreP2.Proofs.H28
