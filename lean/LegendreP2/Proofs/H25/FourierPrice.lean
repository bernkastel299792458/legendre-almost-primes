import LegendreP2.Proofs.H25.PaymentBlock

/-! S9 §5 and S5 Fourier assembly. Rational whole-box prices from the
product of the two absolute coefficient masses. The same normalized
rational controls DC and every frequency uniformly in the real phase. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton Finset

def rationalHardFee (K k : ℕ) : ℚ :=
  1/(3*k) + (1-k/(K+1 : ℚ))/(K+1 : ℚ)

def rationalFourierBudget (K : ℕ) (P : ℚ) : HardBlockBudget where
  dc := P/(K+1 : ℚ)
  mode := List.ofFn (fun j : Fin K => 2*P*rationalHardFee K (j.val+1))

private theorem fee_bound (K k : ℕ) (l m : ℝ) (hk : 0 < k) (hK : k ≤ K) :
    hardPrice K k l m ≤ (rationalHardFee K k : ℝ) := by
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have KK : (k:ℝ) < K+1 := by exact_mod_cast Nat.lt_succ_of_le hK
  have J : 0 < (K:ℝ)+1 := by positivity
  have w := G17.vaalerBound.1 ((k:ℝ)/(K+1))
    ⟨div_pos kp J, (div_lt_one J).mpr KK⟩
  have πk : (3:ℝ)*k ≤ Real.pi*k := mul_le_mul_of_nonneg_right Real.pi_gt_three.le kp.le
  have hpos : 0 < (3:ℝ)*k := by positivity
  unfold rationalHardFee hardPrice
  push_cast
  apply add_le_add _ le_rfl
  exact ((mul_le_mul_of_nonneg_left (min_le_left 1 _) (div_nonneg w.1 (by positivity))).trans_eq
    (mul_one _)).trans ((div_le_div_of_nonneg_right w.2 (by positivity)).trans
      (one_div_le_one_div_of_le hpos πk))

private theorem triangleMajorant (box : FourierBox) (a b : ℕ → ℂ) (X W N : ℝ)
    (h : (∑ u ∈ box.left, ‖a u‖)*(∑ v ∈ box.right, ‖b v‖) ≤ N) :
    FrequencyMajorant box.left box.right (fun u => ‖a u‖) (fun v => ‖b v‖) X W (fun _ => N) := by
  intro k _ y _ c d hc hd
  unfold singleSum
  apply le_trans (norm_sum_le ..)
  apply le_trans _ h
  rw [sum_mul]
  apply sum_le_sum
  intro u hu
  apply le_trans (norm_sum_le ..)
  rw [mul_sum]
  apply sum_le_sum
  intro v hv
  have normE (t : ℝ) : ‖fourierE t‖ = 1 := by
    simp only [fourierE, Complex.norm_exp_mul_I, Complex.ofReal_im, neg_zero, Real.exp_zero]
  simpa only [norm_mul, normE, mul_one] using
    (mul_le_mul (hc u hu) (hd v hv) (norm_nonneg _) (norm_nonneg _))

/-- The signed identification and step main terms use the actual arithmetic
box. Once its total coefficient mass has a normalized price P, the only
per-mode obligations are the finite rational computation in check. -/
theorem rationalFourier_paid (r : BandRow) (n : ℕ) (o : OuterBlock) (model : OuterKernel)
    (K : ℕ) (P : ℚ) (hP : 0 ≤ P) (ok : (rationalFourierBudget K P).check model o = true)
    (box : FourierBox) (a b : ℕ → ℂ) (X W θ : ℝ) (hW : 0 ≤ W)
    (coeff : (∑ u ∈ box.left, ‖a u‖)*(∑ v ∈ box.right, ‖b v‖) ≤ r.unitMass n * (P:ℝ))
    (signed : (∑ q ∈ (LegendreInputs.primesLT (r.cut n o.hi)).filter
      (fun q : ℕ => r.cut n o.lo ≤ (q:ℝ)), model.remainderAt r n q) ≤
      ‖sawSum box.left box.right a b X θ - sawSum box.left box.right a b (X+W) θ‖)
    (base : 1 < (r.kernel n).D) (mass : 0 ≤ r.unitMass n)
    (fine : ∀ e ∈ o.steps, model.paysStep r n e) : o.Sound r n := by
  let p := rationalFourierBudget K P
  have len : p.mode.length = K := List.length_ofFn
  apply HardBlockBudget.sound ok _ base mass fine
  refine ⟨box,a,b,X,W,θ,(fun _ => r.unitMass n * (P:ℝ)),hW,
    triangleMajorant box a b X W _ coeff,signed,?_,?_⟩
  · rw [len]
    simp only [rationalFourierBudget,Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right coeff (by positivity)
  · intro j
    have hk : j.val+1 ≤ K := Nat.succ_le_of_lt (j.isLt.trans_eq len)
    have bound := mul_le_mul_of_nonneg_left (fee_bound K (j.val+1) W (box.u₀*box.v₀)
      (Nat.succ_pos _) hk) (mul_nonneg mass (Rat.cast_nonneg.mpr hP))
    have bound' := mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 2)
    simp only [rationalFourierBudget,List.getElem_ofFn,List.length_ofFn,
      Rat.cast_mul,Rat.cast_ofNat] at ⊢
    linarith only [bound']

end LegendreP2.Proofs.H25
