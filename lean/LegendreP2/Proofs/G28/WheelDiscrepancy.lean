import LegendreP2.Skeleton.Wheel

/-! S7 EXTENSION_PROOF §I. A single finite period of integer prefix
discrepancies controls every rational half-open quotient interval. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton Finset

private def prefixCount (M n : ℕ) : ℕ := wheelCount M 1 n

private theorem wheel_add (M x a b : ℕ) :
    wheelCount M x (a+b) = wheelCount M x a + wheelCount M (x+a) b := by
  simp only [wheelCount, card_filter, sum_range_add, Nat.add_assoc]

private theorem prefix_period (M n : ℕ) :
    prefixCount M (M+n) = prefixCount M M + prefixCount M n := by
  rw [prefixCount, wheel_add]
  unfold prefixCount
  congr 1
  unfold wheelCount
  congr 1
  ext i
  simp only [mem_filter, show 1+M+i = (1+i)+M by omega, Nat.coprime_add_self_left]

/-- The integer error is scaled by the modulus, so its one-period test
uses only exact integer comparisons. The prefix counts 1 through j. -/
def WheelPrefixBounds (M phi : ℕ) (a b : ℤ) : Prop :=
  wheelCount M 1 M = phi ∧ ∀ j : Fin M,
    a ≤ (M:ℤ)*wheelCount M 1 j.val-(phi:ℤ)*j.val ∧
    (M:ℤ)*wheelCount M 1 j.val-(phi:ℤ)*j.val ≤ b

instance (M phi : ℕ) (a b : ℤ) : Decidable (WheelPrefixBounds M phi a b) := by
  unfold WheelPrefixBounds
  infer_instance

private theorem prefix_extend {M phi : ℕ} {a b : ℤ} (hM : 0 < M)
    (cert : WheelPrefixBounds M phi a b) (n : ℕ) :
    a ≤ (M:ℤ)*prefixCount M n-(phi:ℤ)*n ∧ (M:ℤ)*prefixCount M n-(phi:ℤ)*n ≤ b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < M
    · exact cert.2 ⟨n,hn⟩
    · obtain ⟨lo,hi⟩ := ih (n-M) (by omega)
      have phi_eq : prefixCount M M = phi := cert.1
      have hs : prefixCount M n = phi + prefixCount M (n-M) := by
        simpa only [show M+(n-M)=n by omega, phi_eq] using prefix_period M (n-M)
      rw [hs, Nat.cast_add]
      have ha : (n:ℤ) = M+(n-M : ℕ) := by exact_mod_cast (show n = M+(n-M) by omega)
      constructor <;> nlinarith only [lo,hi,ha,congrArg (fun t : ℤ => phi*t) ha]

/-- For u≤v and d>0 the interval endpoints are the real u/d and v/d.
The quota difference is at most one extra density beyond the integer
prefix oscillation. This is the discrepancy in the pre-sieved square. -/
theorem wheel_discrepancy_of_prefix (M phi : ℕ) (a b : ℤ)
    (hM : 0 < M) (cert : WheelPrefixBounds M phi a b)
    (u v d : ℕ) (huv : u ≤ v) (hd : 0 < d) :
    |(wheelCount M (u/d+1) (v/d-u/d) : ℝ) - (phi:ℝ)/M * (((v:ℝ)-u)/d)| ≤
      ((b:ℝ)-a+phi)/M := by
  let i := u/d
  let j := v/d
  have ij : i ≤ j := Nat.div_le_div_right huv
  have rel : prefixCount M j = prefixCount M i + wheelCount M (u/d+1) (v/d-u/d) := by
    have eq := wheel_add M 1 i (j-i)
    simpa only [prefixCount, show i+(j-i)=j by omega, Nat.add_comm 1 i, i, j] using eq
  have lohi (k : ℕ) : (a:ℝ) ≤ (M:ℝ)*prefixCount M k-(phi:ℝ)*k ∧
      (M:ℝ)*prefixCount M k-(phi:ℝ)*k ≤ (b:ℝ) := by
    rcases prefix_extend hM cert k with ⟨l,r⟩
    exact ⟨by exact_mod_cast l, by exact_mod_cast r⟩
  have lower (k : ℕ) : ((k/d : ℕ) : ℝ) ≤ (k:ℝ)/d := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hd : (0:ℝ)<d)).mpr
    exact_mod_cast Nat.div_mul_le_self k d
  have upper (k : ℕ) : (k:ℝ)/d ≤ ((k/d : ℕ) : ℝ)+1 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hd : (0:ℝ)<d)).mpr
    exact_mod_cast (show k ≤ (k/d+1)*d by
      have := Nat.lt_div_mul_add (a:=k) hd
      rw [Nat.add_mul]; omega)
  have scaled (k : ℕ) : (a:ℝ)-phi ≤ (M:ℝ)*prefixCount M (k/d) - (phi:ℝ)*((k:ℝ)/d) ∧
      (M:ℝ)*prefixCount M (k/d) - (phi:ℝ)*((k:ℝ)/d) ≤ (b:ℝ) := by
    obtain ⟨l,r⟩ := lohi (k/d)
    have hphi : (0:ℝ) ≤ phi := by positivity
    constructor <;> linarith only [l,r,mul_le_mul_of_nonneg_left (lower k) hphi,
      mul_le_mul_of_nonneg_left (upper k) hphi]
  obtain ⟨ui,uj⟩ := scaled u
  obtain ⟨vi,vj⟩ := scaled v
  have eq : (prefixCount M j : ℝ) = prefixCount M i + wheelCount M (u/d+1) (v/d-u/d) := by
    exact_mod_cast rel
  have eqM := congrArg (fun t : ℝ => (M:ℝ)*t) eq
  dsimp only [i, j] at eqM
  have mpos : (0:ℝ)<M := Nat.cast_pos.mpr hM
  have scaledEq :
      ((wheelCount M (u/d+1) (v/d-u/d):ℝ)-(phi:ℝ)/M*(((v:ℝ)-u)/d))*M =
        (M:ℝ)*wheelCount M (u/d+1) (v/d-u/d) - (phi:ℝ)*((v:ℝ)/d) + (phi:ℝ)*((u:ℝ)/d) := by
    field_simp [mpos.ne', (Nat.cast_pos.mpr hd : (0:ℝ)<d).ne']
    <;> ring
  apply abs_le.mpr
  constructor
  · rw [← neg_div, div_le_iff₀ mpos, scaledEq]
    linarith only [ui,uj,vi,vj,eqM]
  · rw [le_div_iff₀ mpos, scaledEq]
    linarith only [ui,uj,vi,vj,eqM]

#print axioms wheel_discrepancy_of_prefix
end LegendreP2.Proofs.G28
