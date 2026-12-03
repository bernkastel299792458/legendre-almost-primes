import SmallRadiusGram

namespace ClosedCusp.BucketGram
open Finset LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.K3
open private subProds_prop not_dvd_of_sub from LegendreP2.Proofs.K3.Walk
set_option maxHeartbeats 0

noncomputable def partialMass (ps : List ℕ) (R : ℕ) : ℝ :=
  ∑ m ∈ (subProds ps).filter (fun m => m < R), ((m.totient:ℕ):ℝ)⁻¹

/-- Add products using p only when the old size bucket fits inside the new radius. -/
theorem insert_free {ps : List ℕ} {p R S : ℕ} (pp : p.Prime)
    (primeFree : ∀ m ∈ subProds ps, ¬p ∣ m) (fit : p*(S-1) < R) :
    partialMass ps R + partialMass ps S / ((p-1:ℕ):ℝ) ≤ partialMass (p::ps) R := by
  classical
  have distinct : Disjoint (subProds ps) ((subProds ps).image (p * ·)) := by
    rw [disjoint_left]
    intro m hm hm'
    obtain ⟨m',_,rfl⟩ := mem_image.mp hm'
    exact primeFree _ hm (dvd_mul_right p m')
  have injective : Set.InjOn (p * ·) ↑((subProds ps).filter (fun m => p*m < R)) :=
    fun a _ b _ h => Nat.eq_of_mul_eq_mul_left pp.pos h
  unfold partialMass
  rw [subProds,filter_union,sum_union (disjoint_filter_filter distinct),filter_image,sum_image injective]
  apply add_le_add le_rfl
  rw [sum_div]
  have subset : (subProds ps).filter (fun m => m < S) ⊆ (subProds ps).filter (fun m => p*m < R) := by
    intro m hm
    obtain ⟨entry,small⟩:=mem_filter.mp hm
    exact mem_filter.mpr ⟨entry,(Nat.mul_le_mul_left p (show m ≤ S-1 by omega)).trans_lt fit⟩
  calc
    _ = ∑ m ∈ (subProds ps).filter (fun m => m < S), (((p*m).totient:ℕ):ℝ)⁻¹ := by
      apply sum_congr rfl
      intro m hm
      have cop:=pp.coprime_iff_not_dvd.mpr (primeFree m (mem_filter.mp hm).1)
      rw [Nat.totient_mul cop, Nat.totient_prime pp, Nat.cast_mul, mul_inv_rev,div_eq_mul_inv]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => by positivity)

theorem insert_bound {ps : List ℕ} {p R S : ℕ} (pp : p.Prime) (primes : ∀ q∈ps, q.Prime)
    (sorted : ps.Pairwise (· < ·)) (below : ∀ q∈ps, p < q) (fit : p*(S-1) < R) :
    partialMass ps R + partialMass ps S / ((p-1:ℕ):ℝ) ≤ partialMass (p::ps) R :=
  insert_free pp (not_dvd_of_sub ps primes sorted p pp below) fit

def atNat (v : Array ℕ) (i : ℕ) : ℕ := v[i]?.getD 0

def Valid (scale : ℕ) (bounds values : Array ℕ) (ps : List ℕ) : Prop :=
  ∀ i, i < bounds.size → (atNat values i:ℝ) ≤ (scale:ℝ)*partialMass ps (atNat bounds i)

def previous (v : Array ℕ) (i shift : ℕ) := if shift ≤ i then atNat v (i-shift) else 0

def check (bounds old new : Array ℕ) (p shift : ℕ) : Bool :=
  (List.range bounds.size).all fun i => decide (
    p*(previous bounds i shift-1) < atNat bounds i ∧
    atNat new i ≤ atNat old i + previous old i shift / (p-1))

theorem step_free {scale p shift : ℕ} {bounds old new : Array ℕ} {ps : List ℕ}
    (pp : p.Prime) (primeFree : ∀ m ∈ subProds ps, ¬p ∣ m)
    (before : Valid scale bounds old ps) (good : check bounds old new p shift=true) :
    Valid scale bounds new (p::ps) := by
  intro i hi
  obtain ⟨fit,num⟩:=of_decide_eq_true (List.all_eq_true.mp good i (List.mem_range.mpr hi))
  have h := insert_free pp primeFree fit
  have prior : (previous old i shift:ℝ) ≤ (scale:ℝ)*partialMass ps (previous bounds i shift) := by
    by_cases ok : shift ≤ i
    · simpa only [previous,if_pos ok] using before (i-shift) (by omega)
    · simp [previous,ok,partialMass]
  have v := (Nat.cast_le (α:=ℝ)).mpr num
  rw [Nat.cast_add] at v
  have div : ((previous old i shift / (p-1):ℕ):ℝ) ≤
      ((scale:ℝ)*partialMass ps (previous bounds i shift))/((p-1:ℕ):ℝ) :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_right prior (Nat.cast_nonneg _))
  calc
    _ ≤ _ := v.trans (add_le_add (before i hi) div)
    _ = (scale:ℝ)*(partialMass ps (atNat bounds i) + partialMass ps (previous bounds i shift)/((p-1:ℕ):ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem step {scale p shift : ℕ} {bounds old new : Array ℕ} {ps : List ℕ}
    (pp : p.Prime) (primes : ∀ q∈ps, q.Prime) (sorted : ps.Pairwise (· < ·))
    (below : ∀ q∈ps,p < q) (before : Valid scale bounds old ps) (good : check bounds old new p shift=true) :
    Valid scale bounds new (p::ps) :=
  step_free pp (not_dvd_of_sub ps primes sorted p pp below) before good

theorem start {scale : ℕ} {bounds values : Array ℕ}
    (ok : (List.range bounds.size).all (fun i => decide
      (atNat values i ≤ if 1 < atNat bounds i then scale else 0))=true) :
    Valid scale bounds values [] := by
  intro i hi
  have h:=of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr hi))
  by_cases b : 1 < atNat bounds i
  · have val : atNat values i ≤ scale := by simpa [b] using h
    simpa only [partialMass,subProds,Finset.filter_singleton,if_pos b,sum_singleton,Nat.totient_one,
      Nat.cast_one,inv_one,mul_one] using (Nat.cast_le (α:=ℝ)).mpr val
  · have eq : atNat values i=0 := Nat.eq_zero_of_le_zero (by simpa [b] using h)
    simp only [eq,Nat.cast_zero,partialMass,subProds,Finset.filter_singleton,if_neg b,sum_empty,mul_zero,le_refl]

theorem full {ps : List ℕ} {R C : ℕ} (primes : ∀ q∈ps, q.Prime) (sorted : ps.Pairwise (· < ·))
    (cut : ∀ q∈ps, q<C) : partialMass ps R ≤ gram (gramSupport (R:ℝ) C) := by
  classical
  apply sum_le_sum_of_subset_of_nonneg (f:=fun m : ℕ => ((m.totient:ℕ):ℝ)⁻¹) ?_ (fun _ _ _ => by positivity)
  intro m hm
  obtain ⟨inside,small⟩:=mem_filter.mp hm
  obtain ⟨pos,sq,divs⟩:=subProds_prop ps primes sorted m inside
  simp only [gramSupport,mem_filter,mem_range,Nat.ceil_natCast]
  exact ⟨small,pos,sq,fun p hp => by exact_mod_cast cut p (divs p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))⟩

#print axioms insert_bound
#print axioms step
#print axioms start
#print axioms full
end ClosedCusp.BucketGram
