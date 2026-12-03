import LegendreP2.Proofs.H28.WheelSquare

/-! U2t, S7 §I. Compute the presieved Gram form by summing the integer
coefficients on multiples of k. No squarefreeness test is required for
the chosen coefficients. A partial coprime factorization bounds φ(k). -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 Finset

def wheelSupport (B M : ℕ) : Finset ℕ := (Icc 1 B).filter (·.Coprime M)

private theorem inSupport (B M d : ℕ) :
    d ∈ wheelSupport B M ↔ (1 ≤ d ∧ d ≤ B) ∧ d.Coprime M := by
  simp [wheelSupport]

private theorem closedSupport (B M : ℕ) {n : ℕ} (hn : n ∈ wheelSupport B M)
    (d : ℕ) (hd : d ∣ n) : d ∈ wheelSupport B M := by
  obtain ⟨⟨hpos, max⟩, cop⟩ := (inSupport _ _ _).mp hn
  exact (inSupport _ _ _).mpr ⟨⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (by omega) hd),
      (Nat.le_of_dvd hpos hd).trans max⟩, cop.of_dvd_left hd⟩

def multipleSum (B M : ℕ) (coeff : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Icc 1 (B/k), if (i*k).Coprime M then coeff (i*k) else 0

theorem multipleSum_eq (B M : ℕ) (coeff : ℕ → ℤ) (k : ℕ) (positive : 0 < k) :
    (∑ d ∈ (wheelSupport B M).filter (k ∣ ·), coeff d) = multipleSum B M coeff k := by
  unfold multipleSum
  rw [← sum_filter]
  apply sum_bij' (fun d _ => d/k) (fun j _ => j*k)
  · intro d hd
    obtain ⟨hs, dv⟩ := mem_filter.mp hd
    obtain ⟨⟨pos, bound⟩, cop⟩ := (inSupport _ _ _).mp hs
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd pos dv) positive,
      Nat.div_le_div_right bound⟩, by rwa [Nat.div_mul_cancel dv]⟩
  · intro j hj
    obtain ⟨hb, cop⟩ := mem_filter.mp hj
    obtain ⟨jpos, bnd⟩ := mem_Icc.mp hb
    exact mem_filter.mpr ⟨(inSupport _ _ _).mpr ⟨⟨Nat.mul_pos jpos positive,
      (Nat.le_div_iff_mul_le positive).mp bnd⟩, cop⟩, dvd_mul_left k j⟩
  · intro d hd
    exact Nat.div_mul_cancel (mem_filter.mp hd).2
  · intro j _
    exact Nat.mul_div_cancel j positive
  · intro d hd
    rw [Nat.div_mul_cancel (mem_filter.mp hd).2]

def normalizedWeight (coeff : ℕ → ℤ) (Z : ℕ) (d : ℕ) : ℚ :=
  d * (coeff d : ℚ) / Z

private theorem normalizedCoordinate (B M Z : ℕ) (coeff : ℕ → ℤ) (k : ℕ) (positive : 0 < k) :
    (∑ d ∈ (wheelSupport B M).filter (k ∣ ·), normalizedWeight coeff Z d / d) =
    (multipleSum B M coeff k : ℚ)/Z := by
  rw [← multipleSum_eq _ _ _ _ positive]
  push_cast
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro d hd
  have dp := ((inSupport _ _ _).mp (mem_filter.mp hd).1).1.1
  have dn : (d:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold normalizedWeight
  by_cases hZ : Z = 0
  · simp [hZ]
  · have z : (Z:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hZ
    field_simp

theorem wheelGram_multiples (B M Z : ℕ) (coeff : ℕ → ℤ) :
    wheelGram (wheelSupport B M) (normalizedWeight coeff Z) =
      (∑ k ∈ wheelSupport B M, (k.totient : ℤ)*(multipleSum B M coeff k)^2 : ℤ) / (Z:ℚ)^2 := by
  let S := wheelSupport B M
  let w := normalizedWeight coeff Z
  have pos (d : ℕ) (hd : d ∈ S) : 0 < d := ((inSupport _ _ _).mp hd).1.1
  have diag := presieved_square_diagonal S (fun d => (w d : ℝ))
    (fun _ hd => closedSupport _ _ hd) (fun d hd => (pos d hd).ne')
  have qr : wheelGram S w = ∑ k ∈ S, (k.totient : ℚ)*
      (∑ d ∈ S with k ∣ d, w d / (d : ℚ))^2 := by
    unfold wheelGram
    unfold gramForm at diag
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact diag
  change wheelGram S w = _
  rw [qr]
  push_cast
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro k hk
  rw [normalizedCoordinate B M Z coeff k (pos k hk), div_pow, mul_div_assoc]

/-- If the supplied factors do not split the argument into coprime
pieces, the trivial totient bound is still valid. -/
def phiUpper (n : ℕ) : List ℕ → ℕ
  | [] => if n = 1 then 1 else n-1
  | p :: ps => if 1 < p ∧ p ∣ n ∧ (n/p).Coprime p
      then phiUpper (n/p) ps * (p-1) else n

theorem totient_le_phiUpper (n : ℕ) (factors : List ℕ) : n.totient ≤ phiUpper n factors := by
  induction factors generalizing n with
  | nil =>
    simp only [phiUpper]
    split_ifs with h
    · simp [h]
    · by_cases pos : 1 < n
      · have := Nat.totient_lt n pos
        omega
      · have : n = 0 := by omega
        simp [this]
  | cons p ps ih =>
    simp only [phiUpper]
    split_ifs with h
    · have he : n.totient = (n/p).totient*p.totient := by
        rw [← Nat.totient_mul h.2.2, Nat.div_mul_cancel h.2.1]
      rw [he]
      exact Nat.mul_le_mul (ih _) (Nat.le_sub_one_of_lt (Nat.totient_lt p h.1))
    · exact Nat.totient_le n

def wheelGramUpperNum (B M : ℕ) (coeff : ℕ → ℤ) (factors : ℕ → List ℕ) : ℤ :=
  ∑ k ∈ wheelSupport B M, let t := multipleSum B M coeff k
    if t = 0 then 0 else (phiUpper k (factors k) : ℤ) * t^2

def wheelNormNum (B M : ℕ) (coeff : ℕ → ℤ) : ℤ :=
  ∑ d ∈ wheelSupport B M, (d : ℤ) * |coeff d|

theorem wheelRates_of_moments (B M phi Z : ℕ) (a b : ℤ)
    (coeff : ℕ → ℤ) (factors : ℕ → List ℕ) (G N : ℤ) (main err : ℚ)
    (hB : 1 ≤ B) (hM : 0 < M) (hZ : 0 < Z) (norm : coeff 1 = Z)
    (primeSize : ∀ p ∈ M.primeFactors, p ≤ B)
    (gramCap : wheelGramUpperNum B M coeff factors ≤ G)
    (normCap : wheelNormNum B M coeff ≤ N)
    (delta : 0 ≤ (b:ℚ)-a+phi)
    (mass : phi/(M:ℚ)*((G:ℚ)/(Z:ℚ)^2) ≤ main)
    (remainder : ((b:ℚ)-a+phi)/M*((N:ℚ)/Z)^2 ≤ err) :
    WheelRates M phi a b (wheelSupport B M) (normalizedWeight coeff Z) B main err := by
  have zpos : (0:ℚ) < Z := Nat.cast_pos.mpr hZ
  have mpos : (0:ℚ) < M := Nat.cast_pos.mpr hM
  have hg : (∑ k ∈ wheelSupport B M, (k.totient:ℤ)*(multipleSum B M coeff k)^2) ≤ G := by
    refine le_trans (Finset.sum_le_sum ?_) gramCap
    intro k _
    dsimp only
    split_ifs with zero
    · simp [zero]
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast totient_le_phiUpper k (factors k))
        (sq_nonneg _)
  have raw : wheelNorm (wheelSupport B M) (normalizedWeight coeff Z) = (wheelNormNum B M coeff:ℚ)/Z := by
    unfold wheelNorm normalizedWeight wheelNormNum
    push_cast
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro d _
    rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg d), abs_of_pos zpos]
  refine ⟨hM, (inSupport _ _ _).mpr (by simpa using hB), ?_, ?_, primeSize, ?_, ?_⟩
  · simp [normalizedWeight, norm, zpos.ne']
  · intro d hd
    have ⟨⟨pos, upper⟩, cop⟩ := (inSupport _ _ _).mp hd
    exact ⟨pos, upper, cop⟩
  · rw [wheelGram_multiples]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast hg)
      (sq_nonneg _)) (by positivity)).trans mass
  · have ncap : wheelNorm (wheelSupport B M) (normalizedWeight coeff Z) ≤ (N:ℚ)/Z := by
      rw [raw]
      exact div_le_div_of_nonneg_right (by exact_mod_cast normCap) zpos.le
    have nonneg : 0 ≤ wheelNorm (wheelSupport B M) (normalizedWeight coeff Z) :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg ncap 2)
      (div_nonneg delta mpos.le)).trans remainder

#print axioms wheelGram_multiples
#print axioms totient_le_phiUpper
#print axioms wheelRates_of_moments
end LegendreP2.Proofs.H28
