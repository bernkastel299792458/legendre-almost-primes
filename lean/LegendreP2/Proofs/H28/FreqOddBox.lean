import LegendreP2.Proofs.H28.FreqDensity
import LegendreP2.Proofs.G28.OddDyadic
-- Q6 copy: the import of G28.OddRates (tight-row data) is not needed here.

/-! S7 F-ROS. Price a nonempty dyadic Fourier box in either orientation,
using both the full-block reciprocal estimate and the local right-closed
prime count. The Rosser axis uses the original averaged coefficients. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 LegendreInputs Finset
noncomputable section

private theorem primeMem {x : ℝ} {q : ℕ} : q ∈ primesLT x ↔ (q:ℝ) < x ∧ q.Prime := by
  simp only [primesLT, Nat.mem_primesBelow, Nat.lt_ceil]

private theorem blockReciprocal {Q : Finset ℕ} {lo hi U : ℝ}
    (ord : lo ≤ hi) (hu : 0 ≤ U)
    (mem : ∀ q ∈ Q, q.Prime ∧ lo ≤ q ∧ (q:ℝ) < hi ∧ (q:ℝ) ≤ U) :
    (Q.card:ℝ) ≤ U*(Hleft hi - Hleft lo) := by
  have sub : primesLT lo ⊆ primesLT hi := fun q hq =>
    primeMem.mpr ⟨(primeMem.mp hq).1.trans_le ord, (primeMem.mp hq).2⟩
  have subset : Q ⊆ primesLT hi \ primesLT lo := by
    intro q hq
    obtain ⟨hp, low, high, _⟩ := mem q hq
    exact mem_sdiff.mpr ⟨primeMem.mpr ⟨high,hp⟩, fun h => low.not_gt (primeMem.mp h).1⟩
  calc
    _ = ∑ _q ∈ Q, (1:ℝ) := by simp
    _ ≤ ∑ q ∈ Q, U*(q:ℝ)⁻¹ := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hp, _, _, qu⟩ := mem q hq
      rw [← div_eq_mul_inv]
      exact (one_le_div (by exact_mod_cast hp.pos)).mpr qu
    _ ≤ ∑ q ∈ primesLT hi \ primesLT lo, U*(q:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg subset (by intros; positivity)
    _ = _ := by rw [← mul_sum, sum_sdiff_eq_sub sub]; rfl

/-- Fourier box density from the V6 qnorm formula. The variables `x₀,x₁`
are the actual log-cutoffs. `s` and `y` are fixed lower bounds for the
local half-box logarithm and the block's first log-cutoff. -/
def oddPrimeDensity (x₀ x₁ s y : ℝ) : ℝ :=
  min (33/128) (min (Real.log (x₁/x₀) + (42/100)/y^3)
    (1/(2*s) + (42/100)/s^3))

theorem oddPrimeBox_count (h : PrimeEstimates) (I : Finset ℕ)
    (U x₀ x₁ s y : ℝ) (hu : 128 ≤ U) (axis : I ⊆ oddAxis U)
    (hxy : x₀ ≤ x₁) (hy : 23 ≤ y) (hyx : y ≤ x₀)
    (hs : 23 ≤ s) (hsU : s ≤ Real.log (U/2))
    (pr : ∀ q ∈ I, q.Prime ∧ Real.exp x₀ ≤ q ∧ (q:ℝ) < Real.exp x₁) :
    (I.card : ℝ) ≤ oddPrimeDensity x₀ x₁ s y * U := by
  have up : 0 < U := by linarith
  have yp : 0 < y := by linarith
  have x₀p := yp.trans_le hyx
  have x₁p := x₀p.trans_le hxy
  have bounds (q : ℕ) (hq : q ∈ I) : U/2 < q ∧ (q:ℝ) ≤ U := by
    obtain ⟨l,r⟩ := mem_Ioc.mp (mem_filter.mp (axis hq)).1
    exact ⟨(Nat.floor_lt (by positivity)).mp l, (Nat.le_floor_iff up.le).mp r⟩
  have half := rightClosedPrimeCount h.halfBox I U s up hs hsU
    (fun q hq => ⟨(pr q hq).1,bounds q hq⟩)
  have block := blockReciprocal (Q := I) (Real.exp_le_exp.mpr hxy) up.le
    (fun q hq => ⟨(pr q hq).1,(pr q hq).2.1,(pr q hq).2.2,(bounds q hq).2⟩)
  have p₀ := h.h23 (Real.exp x₀) (Real.exp_le_exp.mpr (hy.trans hyx))
  have p₁ := h.h23 (Real.exp x₁) (Real.exp_le_exp.mpr ((hy.trans hyx).trans hxy))
  simp only [center, Real.log_exp] at p₀ p₁
  have err (t : ℝ) (ht : y ≤ t) : (21/100:ℝ)/t^3 ≤ (21/100)/y^3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ yp.le ht 3)
  have delta : Hleft (Real.exp x₁) - Hleft (Real.exp x₀) ≤
      Real.log (x₁/x₀) + (42/100)/y^3 := by
    rw [Real.log_div x₁p.ne' x₀p.ne']
    rw [show (42/100:ℝ)/y^3 = 2*((21/100)/y^3) by ring]
    linarith only [(abs_le.mp p₀).1, (abs_le.mp p₁).2, err x₀ hyx, err x₁ (hyx.trans hxy)]
  have count : (I.card:ℝ) ≤ ((oddAxis U).card:ℝ) := by exact_mod_cast card_le_card axis
  unfold oddPrimeDensity
  rw [min_mul_of_nonneg _ _ up.le, min_mul_of_nonneg _ _ up.le]
  exact le_min (count.trans (oddAxisCount U hu))
    (le_min ((block.trans (mul_le_mul_of_nonneg_left delta up.le)).trans_eq (mul_comm ..))
      (half.trans_eq (mul_comm ..)))

/-- Exactly the orientation-dependent frequency family used by OddACJob. -/
theorem oddBox_frequency_paid (f : FourierAPI) (h : PrimeEstimates)
    (I J : Finset ℕ) (U V x₀ x₁ s y X H L α : ℝ) (w b : ℕ → ℝ)
    (outer : Bool) (hu : 128 ≤ U) (hv : 128 ≤ V) (hx : 0 < X)
    (hi : I ⊆ oddAxis U) (hj : J ⊆ oddAxis V)
    (hxy : x₀ ≤ x₁) (hy : 23 ≤ y) (hyx : y ≤ x₀)
    (hs : 23 ≤ s) (hsU : s ≤ Real.log (U/2))
    (pr : ∀ q ∈ I, q.Prime ∧ Real.exp x₀ ≤ q ∧ (q:ℝ) < Real.exp x₁)
    (pa : 0 < α) (aw : ∀ q ∈ I, |w q| ≤ α) (bw : ∀ d ∈ J, |b d| ≤ 1)
    (cl : 1 + Real.log (if outer then V else U) ≤ L) :
    let d := oddPrimeDensity x₀ x₁ s y
    let η : ℝ := 33/128
    if outer then FrequencyMajorant I J (fun q => |w q|) (fun d => |b d|) X H
      (fun k => α*oddFrequencyRate U V d η η L (k*X) (k*(X+H)))
    else FrequencyMajorant J I (fun d => |b d|) (fun q => |w q|) X H
      (fun k => α*oddFrequencyRate V U η d η L (k*X) (k*(X+H))) := by
  let d := oddPrimeDensity x₀ x₁ s y
  have qc := oddPrimeBox_count h I U x₀ x₁ s y hu hi hxy hy hyx hs hsU pr
  change (I.card:ℝ) ≤ d*U at qc
  have dp : 0 ≤ d := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans qc) (by linarith : 0 < U)
  have dc : (J.card:ℝ) ≤ (33/128)*V :=
    (show (J.card:ℝ) ≤ ((oddAxis V).card:ℝ) by exact_mod_cast card_le_card hj).trans (oddAxisCount V hv)
  have ep : 0 ≤ (33/128:ℝ) := by norm_num
  cases outer
  · simp only [Bool.false_eq_true, ite_false] at cl ⊢
    simpa [d] using oddBox_majorant f V U (33/128) d (33/128) L X H 1 α J I
      (fun j => |b j|) (fun q => |w q|) (by linarith) (by linarith) hx ep dp ep hj hi dc qc
      (oddAxisCount V hv) cl (by norm_num) pa bw aw
  · simp only [ite_true] at cl ⊢
    simpa [d] using oddBox_majorant f U V d (33/128) (33/128) L X H α 1 I J
      (fun q => |w q|) (fun j => |b j|) (by linarith) (by linarith) hx dp ep ep hi hj qc dc
      (oddAxisCount U hu) cl pa (by norm_num) aw bw

#print axioms oddPrimeBox_count
#print axioms oddBox_frequency_paid
end
end LegendreP2.Proofs.H28
