import LegendreP2.Proofs.G25.Data

/-! S9 §5. Every actual prime of a frozen cell belongs to the exterior
band. The two rational cut inequalities certify the support of the
selected W3 square at all such primes throughout the closed row. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton

private theorem blockLimits {a z : ℚ} {bs : List OuterBlock}
    (h : blocksFit a bs z = true) :
    a ≤ z ∧ ∀ b ∈ bs, a ≤ b.lo ∧ b.hi ≤ z := by
  induction bs generalizing a with
  | nil => simp [blocksFit] at h; simp [h]
  | cons b bs ih =>
    simp only [blocksFit, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, hlt, _⟩, _⟩, htail⟩ := h
    obtain ⟨hz, hm⟩ := ih htail
    refine ⟨hlt.le.trans hz, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨le_rfl, hz⟩
    · exact ⟨hlt.le.trans (hm _ hx).1, (hm _ hx).2⟩

theorem cell_outer_domain (p : PackedRow) (r : BandRow) (n q c : ℕ)
    (hcheck : (p.receipt r).check r = true) (hm : c ∈ p.codes)
    (hk : (r.kernel n).Valid)
    (hq : q ∈ LegendreInputs.primesLT (r.cut n (cellHi p.grid c)))
    (hl : r.cut n (cellLo p.grid c) ≤ (q : ℝ)) :
    (r.kernel n).z ≤ q ∧ (q : ℝ) < (r.kernel n).y := by
  have fit := (Bool.and_eq_true_iff.mp hcheck).1
  have limits := (blockLimits fit).2 _ (List.mem_map_of_mem (f := blockOfCode r p.grid) hm)
  obtain ⟨blo,bhi⟩ := limits
  change r.b ≤ cellLo p.grid c at blo
  change cellHi p.grid c ≤ r.U at bhi
  have hu : (q : ℝ) < r.cut n (cellHi p.grid c) :=
    Nat.lt_ceil.mp (Nat.lt_of_mem_primesBelow hq)
  constructor
  · apply hk.split.trans (LE.le.trans ?_ hl)
    exact Real.rpow_le_rpow_of_exponent_le hk.base.le (Rat.cast_le.mpr blo)
  · exact hu.trans_le (Real.rpow_le_rpow_of_exponent_le hk.base.le (Rat.cast_le.mpr bhi))

def radiusFits (r : BandRow) (grid c : ℕ) (rad cut : ℚ) : Prop :=
  0 < rad ∧ cut ≤ max r.a (min (cellLo grid c) ((1 - cellHi grid c) / 2))

instance (r : BandRow) (grid c : ℕ) (rad cut : ℚ) :
    Decidable (radiusFits r grid c rad cut) := inferInstanceAs (Decidable (_ ∧ _))

theorem cell_square_domain (p : PackedRow) (r : BandRow) (n q c : ℕ) (rad cut : ℚ)
    (hk : (r.kernel n).Valid)
    (hq : q ∈ LegendreInputs.primesLT (r.cut n (cellHi p.grid c)))
    (hl : r.cut n (cellLo p.grid c) ≤ (q : ℝ)) (fit : radiusFits r p.grid c rad cut) :
    1 < r.cut n rad ∧ (0 < r.cut n cut ∧ r.cut n cut ≤ (r.kernel n).cut q) := by
  let D := (r.kernel n).D
  have hD : 0 < D := zero_lt_one.trans hk.base
  have hqp := Nat.prime_of_mem_primesBelow (show q ∈ Nat.primesBelow _ from hq)
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hqp.pos
  have hhi : (q : ℝ) ≤ r.cut n (cellHi p.grid c) :=
    (Nat.lt_ceil.mp (Nat.lt_of_mem_primesBelow hq)).le
  refine ⟨Real.one_lt_rpow hk.base (Rat.cast_pos.mpr fit.1), Real.rpow_pos_of_pos hD _, ?_⟩
  rcases le_max_iff.mp fit.2 with ha | hmid
  · apply le_max_of_le_left
    exact Real.rpow_le_rpow_of_exponent_le hk.base.le (Rat.cast_le.mpr ha)
  · apply le_max_of_le_right
    have hlow := hmid.trans (min_le_left _ _)
    have hu := hmid.trans (min_le_right _ _)
    have he : cut + cut + cellHi p.grid c ≤ 1 := by linarith
    refine le_min ((Real.rpow_le_rpow_of_exponent_le hk.base.le
      (Rat.cast_le.mpr hlow)).trans hl) ?_
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ hqpos).mpr
    apply (mul_le_mul_of_nonneg_left hhi (sq_nonneg (r.cut n cut))).trans
    change (D ^ (cut : ℝ))^2 * D ^ (cellHi p.grid c : ℝ) ≤ D
    rw [sq, ← Real.rpow_add hD, ← Real.rpow_add hD]
    have hx : (cut:ℝ) + cut + (cellHi p.grid c : ℝ) ≤ (1 : ℝ) := by exact_mod_cast he
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk.base.le hx

def cellRadiusCheck (p : PackedRow) (r : BandRow) (c : ℕ) : Bool :=
  if recipeNumber c = 0 then true else
    match p.squareRadii c with
    | none => false
    | some (rad,cut) => decide (radiusFits r p.grid c rad cut)

def rowRadiusCheck (i : Fin 38) : Bool :=
  let p := packedRow i
  p.codes.all (cellRadiusCheck p (frozenRow i).band)

theorem radius_of_check {i : Fin 38} (h : rowRadiusCheck i = true)
    (c : ℕ) (hm : c ∈ (packedRow i).codes) (hsq : recipeNumber c ≠ 0) :
    ∃ rad cut, (packedRow i).squareRadii c = some (rad,cut) ∧
      radiusFits (frozenRow i).band (packedRow i).grid c rad cut := by
  have hc := List.all_eq_true.mp h _ hm
  simp only [cellRadiusCheck,ite_eq_right hsq] at hc
  cases eq : (packedRow i).squareRadii c with
  | none => simp [eq] at hc
  | some pair =>
    obtain ⟨a, b⟩ := pair
    exact ⟨a,b,rfl,by simpa [eq] using hc⟩

end LegendreP2.Proofs.G25
