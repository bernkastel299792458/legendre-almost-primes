import LegendreP2.Proofs.H25.WheelSquareSupport
import LegendreP2.Proofs.G12.Support

/-! S9 §5. Certify the signed first lcm moment of a fixed Selberg square.
Kernel integers scale the coefficients by a common T. Sorting is only for
speed: consecutive matching lattice periods may always be combined. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25 Finset

def supportList (R C : ℕ) : List ℕ :=
  (List.range R).filter fun d => decide (0 < d ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, p < C)

private theorem supportList_set (R C : ℕ) : (supportList R C).toFinset = squareSupport R C := by
  ext d
  simp [supportList, squareSupport]

private theorem supportList_nodup (R C : ℕ) : (supportList R C).Nodup :=
  List.Nodup.filter _ List.nodup_range

/-- The first word gives a field width. Later words hold 32 fields each.
An even field stores a nonnegative coefficient; an odd field stores minus its half. -/
def weightValue (a : Array ℤ) (i : ℕ) : ℤ :=
  let bits := (a[0]?.getD 0).toNat
  let word := (a[i/32+1]?.getD 0).toNat
  let field := (word >>> (bits*(i%32))) % 2^bits
  if field%2 = 0 then ((field/2:ℕ):ℤ) else -((field/2:ℕ):ℤ)

def integerWeightCheck (R C T : ℕ) (a : Array ℤ) : Bool :=
  let S := squareSupport R C
  let g := ∑ j ∈ S, squareInvPhi j
  decide (0 < T ∧ ∀ i ∈ S,
    (weightValue a i:ℚ) = T*i*(∑ j ∈ S.filter (i ∣ ·),
      (ArithmeticFunction.moebius (j/i):ℚ) * (ArithmeticFunction.moebius j:ℚ) * squareInvPhi j)/g)

private theorem weight_sound (R C T : ℕ) (a : Array ℤ) (ok : integerWeightCheck R C T a = true) :
    0 < T ∧ ∀ i ∈ gramSupport R C, (weightValue a i:ℝ) = T*selbergCoeff (gramSupport R C) i := by
  simp only [integerWeightCheck,decide_eq_true_eq] at ok
  refine ⟨ok.1,?_⟩
  rw [squareSupport_eq]
  intro i hm
  have h := congrArg (Rat.cast (K := ℝ)) (ok.2 i hm)
  have castPhi (j : ℕ) : (squareInvPhi j : ℝ) = (j.totient:ℝ)⁻¹ := by
    simp only [squareInvPhi,Rat.cast_inv,Rat.cast_natCast,← Nat.totient_eq_div_primeFactors_mul]
  simp only [Rat.cast_intCast,Rat.cast_mul,Rat.cast_natCast,Rat.cast_div,Rat.cast_sum,castPhi] at h
  rw [h]
  unfold selbergCoeff gram
  simp_rw [div_mul_eq_div_div,div_right_comm _ (∑ _ ∈ _, _)]
  rw [← sum_div]
  simp only [div_eq_mul_inv]
  ring

def lcmProducts (as bs : List ℕ) (a : Array ℤ) : List (ℕ × ℤ) :=
  as.flatMap fun i => bs.map fun j => (Nat.lcm i j, weightValue a i * weightValue a j)

def lcmMomentSweep (m : ℕ) (c : ℤ) : List (ℕ × ℤ) → ℕ
  | [] => m*c.natAbs
  | (k,v)::xs =>
    if k=m then lcmMomentSweep m (c+v) xs
    else m*c.natAbs + lcmMomentSweep k v xs

/-- A structurally recursive bucket sort, reducing in the proof kernel. -/
def squareRadix {α : Type} (key : α → ℕ) : ℕ → List α → List α
  | 0, xs => xs
  | k+1, xs =>
    if xs.length ≤ 1 then xs else
      let low := fun x => !(key x).testBit k
      squareRadix key k (xs.filter low) ++ squareRadix key k (xs.filter fun x => !low x)

theorem squareRadix_perm {α : Type} (key : α → ℕ) (k : ℕ) (xs : List α) :
    (squareRadix key k xs).Perm xs := by
  induction k generalizing xs with
  | zero => exact .refl _
  | succ k ih =>
    rw [squareRadix]
    split
    · exact .refl _
    · exact ((ih _).append (ih _)).trans (List.filter_append_perm _ xs)

def sortPeriods (raw : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  squareRadix Prod.fst ((raw.foldl (fun (acc : ℕ) (p : ℕ × ℤ) => max acc p.1) 0).log2+1) raw

def lcmPriceTerms (raw : List (ℕ × ℤ)) : ℕ :=
  lcmMomentSweep 0 0 (sortPeriods raw)

def mergedMomentCheck (R C T M : ℕ) (a : Array ℤ) : Bool :=
  let l := supportList R C
  decide (lcmPriceTerms (lcmProducts l l a) ≤ (M*T)^2)

def lcmEvaluate (E : ℕ → ℝ) (xs : List (ℕ × ℤ)) : ℝ :=
  (xs.map fun p => (p.2:ℝ)*E p.1).sum

theorem lcmEvaluate_append (E : ℕ → ℝ) (x y : List (ℕ × ℤ)) :
    lcmEvaluate E (x++y) = lcmEvaluate E x + lcmEvaluate E y := by simp [lcmEvaluate]

theorem lcmProducts_eval (E : ℕ → ℝ) (as bs : List ℕ) (a : Array ℤ) :
    lcmEvaluate E (lcmProducts as bs a) =
      (as.map fun i => (bs.map fun j => (weightValue a i:ℝ)*(weightValue a j:ℝ)*E (i.lcm j)).sum).sum := by
  induction as with
  | nil => simp [lcmEvaluate,lcmProducts]
  | cons i is ih =>
    simp only [lcmProducts,List.flatMap_cons,lcmEvaluate_append,List.map_cons,List.sum_cons]
    rw [← ih]
    simp [lcmEvaluate,List.map_map,Function.comp_def,Int.cast_mul,lcmProducts]

private theorem sweep_bound (E : ℕ → ℝ) (B : ℝ) (hE : ∀ m : ℕ, |E m| ≤ B*m)
    (xs : List (ℕ × ℤ)) (m : ℕ) (c : ℤ) :
    |(c:ℝ)*E m + lcmEvaluate E xs| ≤ B*lcmMomentSweep m c xs := by
  have single (d : ℕ) (z : ℤ) : |(z:ℝ)*E d| ≤ B*((d*z.natAbs:ℕ):ℝ) := by
    have hz : (z.natAbs:ℝ) = |(z:ℝ)| := by
      calc
        _ = ((z.natAbs:ℤ):ℝ) := by rw [Int.cast_natCast]
        _ = ((|z|:ℤ):ℝ) := by rw [Int.natCast_natAbs]
        _ = _ := Int.cast_abs
    rw [abs_mul,Nat.cast_mul,hz]
    calc
      _ ≤ |(z:ℝ)| * (B*d) := mul_le_mul_of_nonneg_left (hE d) (abs_nonneg _)
      _ = _ := by push_cast; ring
  induction xs generalizing m c with
  | nil => simpa [lcmMomentSweep,lcmEvaluate] using single m c
  | cons p xs ih =>
    rcases p with ⟨k,v⟩
    simp only [lcmMomentSweep,lcmEvaluate,List.map_cons,List.sum_cons]
    by_cases h : k=m
    · subst k
      rw [if_pos rfl]
      convert ih m (c+v) using 1
      simp only [lcmEvaluate,Int.cast_add]; ring_nf
    · rw [if_neg h,Nat.cast_add,mul_add]
      calc
        _ ≤ |(c:ℝ)*E m| + |(v:ℝ)*E k+lcmEvaluate E xs| := by
          simpa only [add_assoc,lcmEvaluate] using abs_add_le ((c:ℝ)*E m) ((v:ℝ)*E k+lcmEvaluate E xs)
        _ ≤ _ := add_le_add (single m c) (ih k v)

/-- A supplied integer bounds the unnormalized signed lattice-error sum. -/
def LcmPrice (R C T M : ℕ) (a : Array ℤ) : Prop :=
  ∀ E : ℕ → ℝ, ∀ B : ℝ, 0 ≤ B → (∀ m : ℕ, |E m| ≤ B*m) →
    |lcmEvaluate E (lcmProducts (supportList R C) (supportList R C) a)| ≤ B*((M:ℝ)*T)^2

theorem lcmPriceTerms_sound (raw : List (ℕ × ℤ)) (E : ℕ → ℝ) (B : ℝ)
    (hE : ∀ m : ℕ, |E m| ≤ B*m) : |lcmEvaluate E raw| ≤ B*lcmPriceTerms raw := by
  let sorted := sortPeriods raw
  have perm : lcmEvaluate E sorted = lcmEvaluate E raw :=
    ((squareRadix_perm Prod.fst _ raw).map _).sum_eq
  change |lcmEvaluate E raw| ≤ B*(lcmMomentSweep 0 0 sorted : ℕ)
  simpa only [Int.cast_zero,zero_mul,zero_add,perm] using sweep_bound E B hE sorted 0 0

theorem squarePhase_of_lcmPrice (api : SelbergAPI) (R C T M : ℕ) (a : Array ℤ)
    (hc : integerWeightCheck R C T a = true)
    (price : LcmPrice R C T M a) (r : BandRow) (n q : ℕ)
    (hn : 0 < n) (hq : 0 < q) (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) :
    squarePhase r n q (gramSupport R C) ≤ (q:ℝ)/(4*r.delta*(2*n))*(M:ℝ)^2 := by
  let S := gramSupport (R:ℝ) (C:ℝ)
  let l := supportList R C
  let raw := lcmProducts l l a
  let B := (q:ℝ)/(4*r.delta*(2*n))
  let E0 (d : ℕ) := latticeError ((n:ℝ)^2) (2*n) ((q*d:ℕ):ℝ) 0 r.delta
  let E (d : ℕ) := if d=0 then 0 else E0 d
  have hB : 0 ≤ B := div_nonneg (Nat.cast_nonneg _) (by have := hd.1; positivity)
  have hE (m : ℕ) : |E m| ≤ B*m := by
    by_cases h : m=0
    · simp [h,E]
    · have hh := (api.smooth ((n:ℝ)^2) (2*n) ((q*m:ℕ):ℝ) 0 r.delta (by positivity)
        (Nat.cast_pos.mpr (Nat.mul_pos hq (Nat.pos_of_ne_zero h))) hd).trans (min_le_right _ _)
      simp only [E,if_neg h,E0]
      exact hh.trans_eq (by dsimp [B]; push_cast; ring)
  have ⟨hT,hw⟩ := weight_sound R C T a hc
  have hl : l.toFinset = S := (supportList_set R C).trans (squareSupport_eq R C).symm
  have hsum (f : ℕ → ℝ) : (l.map f).sum = ∑ i ∈ S, f i := by
    rw [← hl]; exact (List.sum_toFinset f (supportList_nodup ..)).symm
  have hh : lcmEvaluate E raw = (T:ℝ)^2 * squarePhase r n q S := by
    rw [lcmProducts_eval,hsum]
    simp_rw [hsum]
    change _ = (T:ℝ)^2 * ∑ d ∈ lcmSupport S, lcmCoeff S (selbergCoeff S) d * E0 d
    rw [← api.lcm S (selbergCoeff S) E0,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hpos := Nat.lcm_pos ((mem_filter.mp hi).2.1) ((mem_filter.mp hj).2.1)
    rw [hw i hi,hw j hj]
    simp only [E,if_neg hpos.ne']
    ring
  have hbound := price E B hB hE
  change |lcmEvaluate E raw| ≤ _ at hbound
  rw [hh] at hbound
  have hlast := (le_abs_self _).trans hbound
  apply (le_of_mul_le_mul_left ?_ (sq_pos_of_pos (Nat.cast_pos.mpr hT : 0 < (T:ℝ))))
  exact hlast.trans_eq (by ring)

theorem mergedSquare_phase (api : SelbergAPI) (R C T M : ℕ) (a : Array ℤ)
    (hc : integerWeightCheck R C T a = true)
    (hm : mergedMomentCheck R C T M a = true) (r : BandRow) (n q : ℕ)
    (hn : 0 < n) (hq : 0 < q) (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) :
    squarePhase r n q (gramSupport R C) ≤ (q:ℝ)/(4*r.delta*(2*n))*(M:ℝ)^2 := by
  apply squarePhase_of_lcmPrice api R C T M a hc _ r n q hn hq hd
  intro E B hB hE
  let l := supportList R C
  let terms := lcmProducts l l a
  have upper : (lcmPriceTerms terms:ℝ) ≤ ((M:ℝ)*T)^2 := by
    have h : lcmPriceTerms terms ≤ (M*T)^2 := of_decide_eq_true hm
    exact_mod_cast h
  exact (lcmPriceTerms_sound terms E B hE).trans (mul_le_mul_of_nonneg_left upper hB)

end LegendreP2.Proofs.H25