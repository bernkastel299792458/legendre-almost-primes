import LegendreP2.Proofs.G24.CoarseCap
import LegendreP2.Proofs.G24.PrimeEntries

/-! S9 PROOF §5. A checked sparse list covers the prime-square prefix.
Each log is bounded once for all finite rows. Window multiplicities and
weights are accumulated as integers in units of 2⁻²⁰. -/
namespace LegendreP2.Proofs.G24
open LegendreP2.Skeleton Finset

abbrev PrimeLogEntry := ℕ × ℕ

def PrimeLogCover (a b : ℕ) (es : List PrimeLogEntry) : Prop :=
  ∀ p : ℕ, a ≤ p → p < b → p.Prime →
    ∃ e ∈ es, e.1 = p ∧ tagLogUpper p ≤ (e.2 : ℚ)/4294967296

def primeLogCheck (a b : ℕ) (es : List PrimeLogEntry) : Bool :=
  (List.range (b-a)).all fun i =>
    let p := a+i
    !(2 ≤ p && p.minFac == p) || es.any fun e =>
      p == e.1 && decide (tagLogUpper p ≤ (e.2 : ℚ)/4294967296)

theorem primeLogCheck_sound (a b : ℕ) (es : List PrimeLogEntry)
    (h : primeLogCheck a b es = true) : PrimeLogCover a b es := by
  intro p hlo hhi hp
  have hi : p-a ∈ List.range (b-a) := List.mem_range.mpr (by omega)
  have hel := List.all_eq_true.mp h _ hi
  dsimp only at hel
  rw [show a + (p-a) = p by omega] at hel
  have primeTest : (decide (2 ≤ p) && (p.minFac == p)) = true := by
    simp [hp.two_le, hp.minFac_eq]
  simp only [primeTest, Bool.not_true, Bool.false_or, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hel
  obtain ⟨e, he, hkey, hlog⟩ := hel
  exact ⟨e, he, hkey.symm, hlog⟩

theorem PrimeLogCover.append {a b d : ℕ} {xs ys : List PrimeLogEntry}
    (h : PrimeLogCover a b xs) (h' : PrimeLogCover b d ys) :
    PrimeLogCover a d (xs ++ ys) := by
  intro p hlo hhi hp
  by_cases hb : p < b
  · obtain ⟨e,he,he'⟩ := h p hlo hb hp
    exact ⟨e, List.mem_append_left _ he, he'⟩
  · obtain ⟨e,he,he'⟩ := h' p (le_of_not_gt hb) hhi hp
    exact ⟨e, List.mem_append_right _ he, he'⟩

private def residues30 : List ℕ :=
  [0,1,1,2,2,2,2,3,3,4,4,4,4,5,5,5,5,6,6,6,6,7,7,7,7,8,8,8,8,8]

private def quickWheel (width : ℕ) :=
  8 * (width / 30) + residues30[width % 30]!

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem residue_check :
    ∀ i : Fin 30, wheelCap 30 i ≤ residues30[(i:ℕ)]! := by decide +kernel

private theorem quickWheel_sound (c : TagCell) (hM : c.M = 30) (p : ℕ) :
    c.wheelPositions p ≤ quickWheel (c.positions p) := by
  unfold TagCell.wheelPositions quickWheel
  rw [hM, show Nat.totient 30 = 8 by decide +kernel, Nat.mul_comm _ 8]
  exact Nat.add_le_add_left (residue_check ⟨_, Nat.mod_lt _ (by decide)⟩) _

def prefixEntryCost (c : TagCell) (r : BandRow) (e : PrimeLogEntry) : ℕ :=
  if c.cut < e.1 then
    let w := max 0 (min (r.U-r.V) (((e.2:ℚ)/4294967296)/(r.tau*c.lo)-r.V))
    quickWheel (c.positions e.1) * ⌈1048576*w⌉₊
  else 0

/-- Integer coefficients for an upward-rounded affine function of a stored log. -/
structure PrefixRate where
  slope : ℕ
  shift : ℕ
  denom : ℕ
  cap : ℕ

def PrefixRate.Valid (f : PrefixRate) (c : TagCell) (r : BandRow) : Prop :=
  0 < f.denom ∧ 0 < r.tau*c.lo ∧
  1048576 / (4294967296 * (r.tau*c.lo)) ≤ (f.slope : ℚ)/f.denom ∧
  (f.shift : ℚ)/f.denom ≤ 1048576*r.V ∧ 1048576*(r.U-r.V) ≤ (f.cap : ℚ)

instance PrefixRate.instDecidableValid (f : PrefixRate) (c : TagCell) (r : BandRow) :
    Decidable (f.Valid c r) := by
  unfold PrefixRate.Valid
  infer_instance

def PrefixRate.units (f : PrefixRate) (logHi : ℕ) :=
  min f.cap ((f.slope*logHi - f.shift) ⌈/⌉ f.denom)

def PrefixRate.entry (f : PrefixRate) (c : TagCell) (e : PrimeLogEntry) : ℕ :=
  if c.cut < e.1 then quickWheel (c.positions e.1) * f.units e.2 else 0

private theorem PrefixRate.entry_le (f : PrefixRate) (c : TagCell) (r : BandRow)
    (h : f.Valid c r) (e : PrimeLogEntry) : prefixEntryCost c r e ≤ f.entry c e := by
  obtain ⟨hd, hell, hs, hv, hcap⟩ := h
  unfold prefixEntryCost PrefixRate.entry
  split
  · apply Nat.mul_le_mul_left
    apply Nat.ceil_le.mpr
    unfold PrefixRate.units
    rw [Nat.cast_min, le_min_iff]
    have bound (B : ℕ) (h : 1048576 * min (r.U-r.V)
        (((e.2:ℚ)/4294967296)/(r.tau*c.lo)-r.V) ≤ B) :
        1048576 * max 0 (min (r.U-r.V)
          (((e.2:ℚ)/4294967296)/(r.tau*c.lo)-r.V)) ≤ B := by
      rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 1048576), mul_zero]
      exact max_le (Nat.cast_nonneg _) h
    constructor
    · exact bound _ ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans hcap)
    · apply bound
      apply (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0:ℚ) ≤ 1048576)).trans
      let b := (f.slope*e.2 - f.shift) ⌈/⌉ f.denom
      have hb : f.slope*e.2 - f.shift ≤ f.denom*b :=
        (ceilDiv_le_iff_le_mul hd).mp le_rfl
      have hv' : f.slope*e.2 ≤ f.denom*b+f.shift := by omega
      have hq : (f.slope:ℚ)*e.2 ≤ (f.denom:ℚ)*b+f.shift := by exact_mod_cast hv'
      have h_denom : (0:ℚ) < f.denom := by exact_mod_cast hd
      have h' : (f.slope:ℚ)/f.denom*e.2 - f.shift/f.denom ≤ b := by
        field_simp [h_denom.ne']
        linarith only [hq]
      have hscaled := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℚ) e.2)
      calc
        _ = (1048576/(4294967296*(r.tau*c.lo)))*(e.2:ℚ) - 1048576*r.V := by
          field_simp [hell.ne']
        _ ≤ _ := (sub_le_sub hscaled hv).trans h'
  · exact le_rfl

private theorem term_le_prefix {c : TagCell} {r : BandRow} (hM : c.M = 30)
    (hlo : 0 < r.tau*c.lo) (p : ℕ) (hc : c.cut < p) (e : PrimeLogEntry)
    (hp : e.1 = p) (hl : tagLogUpper p ≤ (e.2 : ℚ)/4294967296) :
    (c.wheelPositions p : ℚ) * c.price r p ≤ (prefixEntryCost c r e : ℚ)/1048576 := by
  subst p
  unfold prefixEntryCost TagCell.price
  rw [ite_eq_left hc, Nat.cast_mul, mul_div_assoc]
  apply mul_le_mul (Nat.cast_le.mpr (quickWheel_sound c hM _)) _ (by positivity) (by positivity)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Nat.cast_le.mpr
  apply Nat.ceil_mono
  gcongr

theorem primeCharge_le_entries (c : TagCell) (r : BandRow) (P : ℕ) (es : List PrimeLogEntry)
    (hM : c.M = 30) (hlo : 0 < r.tau*c.lo) (hc : PrimeLogCover 0 (P+1) es) :
    c.primeCharge r P ≤ (((es.map (prefixEntryCost c r)).sum : ℕ) : ℚ)/1048576 := by
  classical
  let S := (Nat.primesLE P).filter (c.cut < ·)
  let G (e : PrimeLogEntry) := ((prefixEntryCost c r e : ℕ) : ℚ)/1048576
  calc
    c.primeCharge r P ≤ (es.map G).sum := by
      apply sum_le_entries S es Prod.fst
      · intro p hp
        obtain ⟨hm,hcut⟩ := mem_filter.mp hp
        obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp hm
        obtain ⟨e,he,hp,hl⟩ := hc p (Nat.zero_le _) (by omega) hp'
        exact ⟨e,he,hp,term_le_prefix hM hlo p hcut e hp hl⟩
      · intro e _
        dsimp [G]
        positivity
    _ = _ := by
      clear hc
      induction es with
      | nil => simp
      | cons e es ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div, G]
        rw [ih]

theorem finitePrefix_payment (c : TagCell) (r : BandRow) (b : ℚ) (f : PrefixRate)
    (es : List PrimeLogEntry) (cert : PrimeLogCover 0 16385 es)
    (hM : c.M = 30) (hf : f.Valid c r) (hhi : 0 ≤ r.tau*c.hi)
    (hcheck : (((es.map (f.entry c)).sum : ℚ) / 1048576 +
      (2*(c.maxN:ℚ)/16384 + ((c.T:ℚ)+1) + c.last) *
      (max 0 (r.U-r.V) + 1/1048576)) * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*b) :
    c.coarseCharge r 16384 * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*b := by
  have hbound : (es.map (prefixEntryCost c r)).sum ≤ (es.map (f.entry c)).sum :=
    List.sum_le_sum fun e _ => f.entry_le c r hf e
  apply le_trans _ hcheck
  apply mul_le_mul_of_nonneg_right _ hhi
  unfold TagCell.coarseCharge
  exact add_le_add
    ((primeCharge_le_entries c r 16384 es hM hf.2.1 cert).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hbound) (by norm_num))) le_rfl

end LegendreP2.Proofs.G24
