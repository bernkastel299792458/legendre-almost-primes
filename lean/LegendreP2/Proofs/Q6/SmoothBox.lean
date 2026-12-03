import LegendreP2.Proofs.G20.SmoothFourier
import LegendreP2.Proofs.G16.F2b
import LegendreP2.Proofs.G28.OddBlock

/-! Q6 · smooth (trapezoidal, δ>0) window on one separated Fourier box.

S8 CERT_S8 §1 and SMOOTH_PROOF §格点误差. For δ ≠ 0 the skeleton's `latticeError x h d θ δ`
is the average over a shift of length δh of the hard difference with window (1−δ)h.
For moduli `c·u·v` with `(u,v)` in a `FourierBox`, the substitution `s = c·t` turns the whole
signed box sum into exactly the left side of the G20 `SmoothBound`
(phase `X = x/c`, length `l = (1−δ)h/c`, averaging length `s = δh/c`).
No DC (Fejér) term occurs. This is the δ>0 replacement of `G20.hardFourier_bound` as used by
the hard checkers (`G28.oddBox_frequency`, `G28.HardSignal.original_bound`). -/

namespace LegendreP2.Proofs.Q6
open LegendreP2.Skeleton Finset MeasureTheory
noncomputable section

/-- Signed lattice discrepancies over a box with moduli `c·u·v`. -/
def boxLattice (I J : Finset ℕ) (a b : ℕ → ℝ) (x h c θ δ : ℝ) : ℝ :=
  ∑ u ∈ I, ∑ v ∈ J, a u * b v * latticeError x h (c * u * v) θ δ

/-- The real counterpart of `sawSum` for real weights. -/
def sawR (I J : Finset ℕ) (a b : ℕ → ℝ) (X θ : ℝ) : ℝ :=
  ∑ u ∈ I, ∑ v ∈ J, a u * b v * saw (X / ((u : ℝ) * v) + θ)

theorem sawSum_ofReal (I J : Finset ℕ) (a b : ℕ → ℝ) (X θ : ℝ) :
    sawSum I J (fun u => (a u : ℂ)) (fun v => (b v : ℂ)) X θ = ((sawR I J a b X θ : ℝ) : ℂ) := by
  simp only [sawSum, sawR, Complex.ofReal_sum, Complex.ofReal_mul]

/-- One modulus: the trapezoidal discrepancy as an average over `[0, δh/c]`. -/
theorem lattice_eq_average (x h c D θ δ : ℝ) (hc : 0 < c) (hδ : δ ≠ 0) (hh : h ≠ 0) :
    latticeError x h (c * D) θ δ =
      (∫ t in (0:ℝ)..δ*h/c, saw ((x/c + t)/D + θ) - saw ((x/c + (1-δ)*h/c + t)/D + θ)) /
        (δ*h/c) := by
  let G : ℝ → ℝ := fun t => saw ((x/c + t)/D + θ) - saw ((x/c + (1-δ)*h/c + t)/D + θ)
  have hc0 : c ≠ 0 := hc.ne'
  have key : (∫ s in (0:ℝ)..δ*h, G (s / c)) = c • ∫ t in (0:ℝ)/c..δ*h/c, G t :=
    intervalIntegral.integral_comp_div G hc0
  have point (s : ℝ) : G (s / c) =
      (Int.fract ((x+s)/(c*D)+θ) - 1/2) - (Int.fract ((x+s+(1-δ)*h)/(c*D)+θ) - 1/2) := by
    simp only [G, saw]
    have e1 : (x/c + s/c)/D = (x+s)/(c*D) := by field_simp
    have e2 : (x/c + (1-δ)*h/c + s/c)/D = (x+s+(1-δ)*h)/(c*D) := by field_simp; ring
    rw [e1, e2]
  simp only [point, zero_div, smul_eq_mul] at key
  simp only [latticeError, if_neg hδ]
  rw [key]
  change c * (∫ t in (0:ℝ)..δ*h/c, G t) / (δ*h) = (∫ t in (0:ℝ)..δ*h/c, G t) / (δ*h/c)
  field_simp

private theorem saw_integrable (d X θ s : ℝ) (hd : 0 < d) :
    IntervalIntegrable (fun t => saw ((X+t)/d+θ)) volume 0 s :=
  LegendreP2.Proofs.G20.intervalIntegrable_saw_shift d X θ s hd

/-- The whole box as one average (real form). -/
theorem boxLattice_eq (I J : Finset ℕ) (a b : ℕ → ℝ) (x h c θ δ : ℝ)
    (hc : 0 < c) (hδ : δ ≠ 0) (hh : h ≠ 0)
    (hI : ∀ u ∈ I, 0 < u) (hJ : ∀ v ∈ J, 0 < v) :
    boxLattice I J a b x h c θ δ =
      (∫ t in (0:ℝ)..δ*h/c, sawR I J a b (x/c + t) θ - sawR I J a b (x/c + (1-δ)*h/c + t) θ) /
        (δ*h/c) := by
  let s := δ*h/c
  let G (u v : ℕ) : ℝ → ℝ := fun t =>
    saw ((x/c + t)/((u:ℝ)*v) + θ) - saw ((x/c + (1-δ)*h/c + t)/((u:ℝ)*v) + θ)
  have integ (u v : ℕ) (hu : u ∈ I) (hv : v ∈ J) : IntervalIntegrable (G u v) volume 0 s := by
    have d0 : (0:ℝ) < (u:ℝ)*v := by
      have := hI u hu; have := hJ v hv; positivity
    exact (saw_integrable _ _ _ _ d0).sub (saw_integrable _ _ _ _ d0)
  have expand (t : ℝ) : sawR I J a b (x/c + t) θ - sawR I J a b (x/c + (1-δ)*h/c + t) θ =
      ∑ u ∈ I, ∑ v ∈ J, a u * b v * G u v t := by
    simp only [sawR, G, ← sum_sub_distrib, mul_sub]
  have swap : (∫ t in (0:ℝ)..s, ∑ u ∈ I, ∑ v ∈ J, a u * b v * G u v t) =
      ∑ u ∈ I, ∑ v ∈ J, a u * b v * ∫ t in (0:ℝ)..s, G u v t := by
    rw [intervalIntegral.integral_finset_sum]
    · apply sum_congr rfl; intro u hu
      rw [intervalIntegral.integral_finset_sum]
      · apply sum_congr rfl; intro v hv
        exact intervalIntegral.integral_const_mul _ _
      · intro v hv; exact (integ u v hu hv).const_mul _
    · intro u hu
      have hsum := IntervalIntegrable.sum J (fun v hv => (integ u v hu hv).const_mul (a u * b v))
      simpa only [Finset.sum_fn] using hsum
  simp only [expand]
  change _ = (∫ t in (0:ℝ)..s, ∑ u ∈ I, ∑ v ∈ J, a u * b v * G u v t) / s
  rw [swap, sum_div]
  unfold boxLattice
  apply sum_congr rfl; intro u hu
  rw [sum_div]
  apply sum_congr rfl; intro v hv
  rw [mul_div_assoc, mul_assoc c]
  congr 1
  exact lattice_eq_average x h c ((u:ℝ)*v) θ δ hc hδ hh

/-- Smooth window on one box: no DC term, the G20 tariff only. -/
theorem boxLattice_bound (box : FourierBox) (a b : ℕ → ℝ) (x h c θ δ : ℝ) (price : ℕ → ℝ)
    (hc : 0 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hh : 0 < h)
    (freq : FrequencyMajorant box.left box.right (fun u => |a u|) (fun v => |b v|)
      (x/c) (h/c) price)
    (hsum : Summable (fun i : ℕ =>
      price (i+1) * smoothPrice box (i+1) ((1-δ)*h/c) (δ*h/c))) :
    |boxLattice box.left box.right a b x h c θ δ| ≤
      2 * ∑' i : ℕ, price (i+1) * smoothPrice box (i+1) ((1-δ)*h/c) (δ*h/c) := by
  have hI : ∀ u ∈ box.left, 0 < u := fun u hu => by
    have := box.hu.trans_le (box.u_mem u hu).1; exact_mod_cast this
  have hJ : ∀ v ∈ box.right, 0 < v := fun v hv => by
    have := box.hv.trans_le (box.v_mem v hv).1; exact_mod_cast this
  have hs : 0 < δ*h/c := by positivity
  have hl : 0 ≤ (1-δ)*h/c := by
    have : 0 ≤ 1-δ := by linarith
    positivity
  have freq' : FrequencyMajorant box.left box.right (fun u => ‖(a u : ℂ)‖) (fun v => ‖(b v : ℂ)‖)
      (x/c) ((1-δ)*h/c + δ*h/c) price := by
    have e : (1-δ)*h/c + δ*h/c = h/c := by ring
    simpa only [e, Complex.norm_real, Real.norm_eq_abs] using freq
  have main := LegendreP2.Proofs.G20.smoothFourier_bound box (fun u => (a u : ℂ))
    (fun v => (b v : ℂ)) (x/c) ((1-δ)*h/c) (δ*h/c) θ price hs hl freq' hsum
  simp only [sawSum_ofReal] at main
  simp only [← Complex.ofReal_sub] at main
  rw [intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_eq_abs] at main
  rw [boxLattice_eq _ _ a b x h c θ δ hc hδ.ne' hh.ne' hI hJ, abs_div, abs_of_pos hs]
  exact main

/-- Same bound for the zero-shift lattice of the square kernels (`c = 1`). -/
theorem boxLattice_one (I J : Finset ℕ) (a b : ℕ → ℝ) (x h θ δ : ℝ) :
    boxLattice I J a b x h 1 θ δ =
      ∑ u ∈ I, ∑ v ∈ J, a u * b v * latticeError x h ((u:ℝ) * v) θ δ := by
  simp only [boxLattice, one_mul]

/-- Every smooth discrepancy has absolute value at most one (G16 `lattice_smooth`). -/
theorem smooth_error_abs (x h d θ δ : ℝ) (hh : 0 < h) (hd : 0 < d) (hδ : 0 < δ ∧ δ ≤ 1/2) :
    |latticeError x h d θ δ| ≤ 1 :=
  (LegendreP2.Proofs.G16.lattice_smooth x h d θ δ hh hd hδ).trans (min_le_left _ _)

/-- Partition a box sum along any spatial cover that only omits vanishing coefficients. -/
theorem boxLattice_partition {ι : Type*} (Q M : Finset ℕ) (a b : ℕ → ℝ) (x h c θ δ : ℝ)
    (I : Finset ι) (box : ι → FourierBox)
    (partition : ∀ F : ℕ → ℕ → ℝ, (∀ q d, b d = 0 → F q d = 0) →
      (∑ q ∈ Q, ∑ d ∈ M, F q d) = ∑ i ∈ I, ∑ q ∈ (box i).left, ∑ d ∈ (box i).right, F q d) :
    boxLattice Q M a b x h c θ δ =
      ∑ i ∈ I, boxLattice (box i).left (box i).right a b x h c θ δ := by
  unfold boxLattice
  exact partition (fun q d => a q * b d * latticeError x h (c * q * d) θ δ)
    (fun q d hd => by simp [hd])

/-- Partitioned version of `boxLattice_bound`. -/
theorem boxLattice_boxes {ι : Type*} (Q M : Finset ℕ) (a b : ℕ → ℝ) (x h c θ δ : ℝ)
    (hc : 0 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hh : 0 < h)
    (I : Finset ι) (box : ι → FourierBox) (price : ι → ℕ → ℝ)
    (partition : ∀ F : ℕ → ℕ → ℝ, (∀ q d, b d = 0 → F q d = 0) →
      (∑ q ∈ Q, ∑ d ∈ M, F q d) = ∑ i ∈ I, ∑ q ∈ (box i).left, ∑ d ∈ (box i).right, F q d)
    (freq : ∀ i ∈ I, FrequencyMajorant (box i).left (box i).right (fun u => |a u|)
      (fun v => |b v|) (x/c) (h/c) (price i))
    (hsum : ∀ i ∈ I, Summable (fun k : ℕ =>
      price i (k+1) * smoothPrice (box i) (k+1) ((1-δ)*h/c) (δ*h/c))) :
    |boxLattice Q M a b x h c θ δ| ≤
      ∑ i ∈ I, 2 * ∑' k : ℕ, price i (k+1) * smoothPrice (box i) (k+1) ((1-δ)*h/c) (δ*h/c) := by
  rw [boxLattice_partition Q M a b x h c θ δ I box partition]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  exact boxLattice_bound (box i) a b x h c θ δ (price i) hc hδ hδ1 hh (freq i hi) (hsum i hi)

#print axioms boxLattice_bound
#print axioms boxLattice_boxes
end
end LegendreP2.Proofs.Q6
