import LegendreP2.Proofs.G28.Square

/-! S7 EXTENSION_PROOF §§II, IV. The finite geometry of a whole primary
square is checked on the rational exponents. This turns a Gram price plus
unpaid-mark price into the exact PrimeHeightJob at every actual prime. -/

namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton

def squareCellOK (r : BandRow) (s : AbelStep) (rad cut : ℚ) : Bool :=
  decide (0 < rad ∧ r.a ≤ s.lo ∧ s.hi ≤ r.U ∧ cut ≤ s.lo ∧ cut+cut+s.hi ≤ 1)

def SquareTariff (r : BandRow) (s : AbelStep) (rad cut : ℚ) : Prop :=
  OnRow r fun n => ∀ q ∈ LegendreInputs.primesLT (r.cut n s.hi),
    r.cut n s.lo ≤ (q : ℝ) →
    let k := r.kernel n
    let S := gramSupport (r.cut n rad) (r.cut n cut)
    (k.W-k.w q) * (((1-(r.delta : ℝ))*(2*n)/q) * (1/gram S)) +
      quotientTotal r n q (remainingMarks k q S) ≤ r.unitMass n * s.height / q

theorem squareCell_price (sq : SelbergAPI) (r : BandRow) (j : BlockJob) (s : AbelStep)
    (rad cut : ℚ) (model : j.model = .square rad cut 1)
    (ok : squareCellOK r s rad cut = true)
    (valid : OnRow r fun n => (r.kernel n).Valid)
    (hδ : 0 ≤ (r.delta : ℝ) ∧ (r.delta : ℝ) ≤ 1/2)
    (price : SquareTariff r s rad cut) : PrimeHeightJob r j s := by
  obtain ⟨hrad, hlo, hhi, hcut, hsum⟩ := of_decide_eq_true ok
  intro n hn hc q hq hleft
  rw [model]
  let D := (r.kernel n).D
  have hk := valid n hn hc
  have hd : 0 < D := (zero_lt_one.trans hk.base)
  have mono (u v : ℚ) (huv : u ≤ v) : r.cut n u ≤ r.cut n v :=
    Real.rpow_le_rpow_of_exponent_le hk.base.le (by exact_mod_cast huv)
  have ⟨hu, hp⟩ := Nat.mem_primesBelow.mp hq
  have hright : (q : ℝ) < r.cut n s.hi := Nat.lt_ceil.mp hu
  have hqp : 0 < (q : ℝ) := by exact_mod_cast hp.pos
  have hsize : r.cut n cut ^ 2 * q ≤ D := by
    calc
      _ ≤ r.cut n cut ^ 2 * r.cut n s.hi := mul_le_mul_of_nonneg_left hright.le (sq_nonneg _)
      _ = D ^ ((cut : ℝ) + cut + s.hi) := by
        simp only [BandRow.cut, D, Real.rpow_add hd, pow_two]
      _ ≤ D ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hk.base.le (by exact_mod_cast hsum)
      _ = D := Real.rpow_one _
  have hC : r.cut n cut ≤ (r.kernel n).cut q := by
    apply le_max_of_le_right
    apply le_min ((mono _ _ hcut).trans hleft)
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hqp).mpr hsize)
  have term := outerCharge_square sq r n q rad cut hn hk
    ⟨hp, (mono _ _ hlo).trans hleft, hright.trans_le (mono _ _ hhi)⟩
    (Real.one_lt_rpow hk.base (by exact_mod_cast hrad))
    ⟨Real.rpow_pos_of_pos hd _, hC⟩ hδ
  exact term.trans (add_le_add_left (price n hn hc q hq hleft) _)

#print axioms squareCell_price

end LegendreP2.Proofs.G28
