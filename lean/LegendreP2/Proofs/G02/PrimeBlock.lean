import LegendreP2.Finite.Chains
import LegendreP2.Skeleton.Prefix

/-! S9 PREFIX9_PROOF, closed-block argument: extract the two bracketing
edges from the checked lists, including when the window index is the block end. -/

namespace LegendreP2.Proofs.G02
open LegendreP2.Skeleton

/-- Glue the certified adjacent edges into the scaled-cut interface used by F2. -/
private theorem chainOfChecks (xs : List ℕ) {a z : ℕ} {edge : ℕ × ℕ → Bool}
    (ha : xs.head? = some a) (hz : xs.getLast? = some z)
    (hp : xs.all (fun p => decide p.Prime) = true)
    (he : (xs.zip xs.tail).all edge = true) :
    Finite.Chain (fun p r => edge (p, r) = true) a z := by
  cases xs with
  | nil => simp at ha
  | cons x rest =>
    have hxa : x = a := by simpa using ha
    subst a
    induction rest generalizing x with
    | nil =>
      have hxz : x = z := by simpa using hz
      subst z
      intro s y hl hu
      omega
    | cons y ys ih =>
      obtain ⟨hx, htail⟩ := Bool.and_eq_true_iff.mp hp
      have hy := (Bool.and_eq_true_iff.mp htail).1
      have hedges : edge (x, y) = true ∧ ((y :: ys).zip ys).all edge = true := by
        simpa only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true_iff] using he
      apply Finite.splice (b := y)
      · exact fun _ _ hl hu =>
          ⟨x, y, of_decide_eq_true hx, of_decide_eq_true hy, hl, hu, hedges.1⟩
      · exact ih (x := y) (by simpa only [List.getLast?_cons_cons] using hz)
          htail hedges.2 rfl

theorem primeBlock_sound (b : PrimeBlock) (hc : b.check = true) (n : ℕ)
    (hl : b.lo ≤ n) (hu : n ≤ b.hi) : Good n := by
  unfold PrimeBlock.check at hc
  dsimp only at hc
  split at hc
  next q₀ q₁ p₀ p₁ hq₀ hq₁ hp₀ hp₁ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hlo, hlohi, _, hstart, hend, hpstart, hpend⟩, hqc⟩, hpf⟩, hce⟩, hfe⟩ := hc
    let T := b.k * b.hi
    obtain ⟨q, r, hq, _, hqt, hrt, hgap⟩ :=
      chainOfChecks b.coarse hq₀ hq₁ hqc hce T (n ^ 2)
        (hstart.trans (Nat.pow_le_pow_left hl 2)) ((Nat.pow_le_pow_left hu 2).trans_lt hend)
    have gap : q < r ∧ T * (r - q) ≤ b.span * q := of_decide_eq_true hgap
    have hright : r * T ≤ q * (T + b.span) := by
      have hsum := Nat.sub_add_cancel gap.1.le
      calc
        r * T = ((r - q) + q) * T := by rw [hsum]
        _ ≤ q * (T + b.span) := by nlinarith only [gap.2]
    have fineLeft : p₀ * q ≤ n ^ 2 := calc
      p₀ * q ≤ T * q := Nat.mul_le_mul_right q hpstart
      _ = q * T := Nat.mul_comm ..
      _ ≤ n ^ 2 := hqt
    have fineRight : n ^ 2 < p₁ * q := calc
      n ^ 2 < r * T := hrt
      _ ≤ q * (T + b.span) := hright
      _ ≤ q * p₁ := Nat.mul_le_mul_left q hpend.le
      _ = p₁ * q := Nat.mul_comm ..
    obtain ⟨p, s, _, hs, hpl, hsu, hstep⟩ :=
      chainOfChecks b.fine hp₀ hp₁ hpf hfe q (n ^ 2) fineLeft fineRight
    have stepBound : q * b.k ≤ n := by
      apply Nat.le_of_mul_le_mul_right (c := b.hi) _ (hlo.trans_le hlohi)
      calc
        q * b.k * b.hi = q * T := Nat.mul_assoc ..
        _ ≤ n ^ 2 := hqt
        _ ≤ n * b.hi := by rw [sq]; exact Nat.mul_le_mul_left n hu
    have fineGap : p < s ∧ s - p ≤ 2 * b.k := of_decide_eq_true hstep
    have hs' : s ≤ p + 2 * b.k := by omega
    apply directCheck_sound (w := ⟨s, q⟩)
    apply decide_eq_true
    exact ⟨hs, Or.inr hq, hsu, by
      dsimp only
      nlinarith only [Nat.mul_le_mul_right q hs', hpl, stepBound]⟩
  next => contradiction

end LegendreP2.Proofs.G02
