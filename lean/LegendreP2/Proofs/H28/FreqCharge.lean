import LegendreP2.Proofs.H28.FreqMoments
import LegendreP2.Proofs.G28.Spectrum

/-! S7 FOURIER_PROOF, F-SQ and F-ROS. Combine the checked Vaaler
moments with the three powers of frequency in a separated majorant.
F-SQ keeps the two signed endpoints and both absolute-weight endpoints. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 Finset
noncomputable section

structure FrequencyEnvelope where
  flat : ℝ
  inverse : ℝ
  fourth : ℝ

def FrequencyEnvelope.rate (a : FrequencyEnvelope) (k : ℕ) : ℝ :=
  a.flat + a.inverse*FrequencyPower.invRoot.factor k +
     a.fourth*FrequencyPower.fourthRoot.factor k

def FrequencyEnvelope.charge (a : FrequencyEnvelope) (M : FrequencyPower → ℝ) : ℝ :=
  2*(a.flat*M .flat + a.inverse*M .invRoot + a.fourth*M .fourthRoot)

private theorem weights {K k : ℕ} (hk : k ∈ Icc 1 K) :
    0 ≤ vaalerW (k/(K+1:ℝ))/(Real.pi*k) ∧
    0 ≤ (1-k/(K+1:ℝ))/(K+1:ℝ) := by
  obtain ⟨kl,ku⟩ := mem_Icc.mp hk
  have kp : 0 < (k:ℝ) := by exact_mod_cast kl
  have j : 0 < (K+1:ℝ) := by positivity
  have z1 : (k:ℝ)/(K+1:ℝ) < 1 := (div_lt_one j).mpr
    (by exact_mod_cast (show k < K+1 by omega))
  have w := (LegendreP2.Proofs.G17.vaalerBound.1 _ ⟨div_pos kp j,z1⟩).1
  exact ⟨div_nonneg w (by positivity), div_nonneg (sub_nonneg.mpr z1.le) j.le⟩

private theorem envelope_sum (a : FrequencyEnvelope) (K : ℕ)
    (M : FrequencyPower → ℝ)
    (pos : 0 ≤ a.flat ∧ 0 ≤ a.inverse ∧ 0 ≤ a.fourth)
    (mom : ∀ p, ∑ k ∈ Icc 1 K, gridTerm p K k ≤ M p) :
    2*∑ k ∈ Icc 1 K, a.rate k * gridTerm .flat K k ≤ a.charge M := by
  have decomp (k : ℕ) :
      a.rate k * gridTerm .flat K k = a.flat*gridTerm .flat K k +
        a.inverse*gridTerm .invRoot K k + a.fourth*gridTerm .fourthRoot K k := by
    simp only [FrequencyEnvelope.rate, gridTerm, FrequencyPower.factor]
    ring
  simp only [decomp, sum_add_distrib, ← mul_sum, FrequencyEnvelope.charge]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (mom .flat) pos.1)
    (mul_le_mul_of_nonneg_left (mom .invRoot) pos.2.1))
    (mul_le_mul_of_nonneg_left (mom .fourthRoot) pos.2.2)) (by norm_num)

/-- F-ROS. The box has already supplied a uniform reweighting estimate. -/
theorem hardBox_charge (a : FrequencyEnvelope) (K : ℕ) (price : ℕ → ℝ) (l m : ℝ)
    (M : FrequencyPower → ℝ)
    (pos : 0 ≤ a.flat ∧ 0 ≤ a.inverse ∧ 0 ≤ a.fourth)
    (mom : ∀ p, ∑ k ∈ Icc 1 K, gridTerm p K k ≤ M p)
    (nonneg : ∀ k ∈ Icc 1 K, 0 ≤ price k)
    (bound : ∀ k ∈ Icc 1 K, price k ≤ a.rate k) :
    2*∑ k ∈ Icc 1 K, price k * hardPrice K k l m ≤ a.charge M := by
  apply le_trans _ (envelope_sum a K M pos mom)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro k hk
  have ⟨hc, hd⟩ := weights hk
  have rate : 0 ≤ gridTerm .flat K k := by
    simpa [gridTerm, FrequencyPower.factor] using add_nonneg hc hd
  have le : hardPrice K k l m ≤ gridTerm .flat K k := by
    simp only [hardPrice,gridTerm,FrequencyPower.factor,one_mul]
    exact add_le_add_left (mul_le_of_le_one_right hc (min_le_left _ _)) _
  exact (mul_le_mul_of_nonneg_left le (nonneg k hk)).trans
    (mul_le_mul_of_nonneg_right (bound k hk) rate)

/-- F-SQ. The DC mass is accounted separately on the original support. -/
theorem squareAC_charge {ι : Type*} (s : HardSignal ι) (x h : ℝ) (K : ℕ)
    (a : FrequencyEnvelope) (M : FrequencyPower → ℝ)
    (pos : 0 ≤ a.flat ∧ 0 ≤ a.inverse ∧ 0 ≤ a.fourth)
    (mom : ∀ p, ∑ k ∈ Icc 1 K, gridTerm p K k ≤ M p)
    (ends : ∀ k ∈ Icc 1 K, ∀ y ∈ ({x, x+h} : Finset ℝ),
      ‖s.transform s.weight y k‖ ≤ a.rate k ∧
      ‖s.transform (fun t => |s.weight t|) y k‖ ≤ a.rate k) :
    s.ac x h K ≤ a.charge M := by
  apply le_trans _ (envelope_sum a K M pos mom)
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  have ⟨w₀, v₀⟩ := ends k hk x (by simp)
  have ⟨w₁, v₁⟩ := ends k hk (x+h) (by simp)
  have ⟨hc, hd⟩ := weights hk
  have diff := (norm_sub_le _ _).trans (add_le_add w₀ w₁)
  exact (add_le_add (mul_le_mul_of_nonneg_left diff hc)
    (mul_le_mul_of_nonneg_left (add_le_add v₀ v₁) hd)).trans_eq (by
      simp only [gridTerm, FrequencyPower.factor]; ring)

#print axioms hardBox_charge
#print axioms squareAC_charge
end
end LegendreP2.Proofs.H28
