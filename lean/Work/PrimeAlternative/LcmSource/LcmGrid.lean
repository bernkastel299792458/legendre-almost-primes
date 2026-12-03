import LegendreP2.Proofs.H28.LcmRectangle
import LegendreP2.Proofs.H28.ACLCM

/-! S7 FOURIER_PROOF. Apply the same dyadic rectangles to both true
endpoints and to both signed and absolute lcm transforms. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 Finset
noncomputable section

def lcmGridBill (swap : Bool) (T R Y L A ρ : ℝ) (H : ℕ → ℝ) (P D : Finset ℕ) :=
  ∑ i ∈ P, ∑ j ∈ D, lcmRectangleCost swap (oddBoxTop T i) (oddBoxTop R j) Y L A ρ (H j)

private theorem imageTop {S : Finset ℕ} {T : ℝ} (ax : ∀ n ∈ S, 0 < n ∧ (n:ℝ)≤T)
    {j : ℕ} (hj : j ∈ S.image (oddBin T)) : 1 ≤ oddBoxTop T j := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
  have ⟨pos,hi⟩ := ax n hn
  exact (by exact_mod_cast pos : (1:ℝ) ≤ n).trans (oddBin_mem T n pos hi).2

theorem lcmGridSpacing (Q M : Finset ℕ) (qW mW : ℕ → ℝ) (swap : Bool) (T R Y L A ρ : ℝ)
    (H : ℕ → ℝ) (yp : 0 < Y) (lp : 0≤L) (ap : 0≤A) (rp : 0≤ρ)
    (qa : ∀ q ∈ Q, 0 < q ∧ (q:ℝ)≤T) (ma : ∀ m ∈ M, 0 < m ∧ (m:ℝ)≤R)
    (lq : 1+Real.log (2*T+2) ≤ L) (lm : 1+Real.log (2*R+2) ≤ L)
    (qc : ∀ i ∈ Q.image (oddBin T), ((boxFiber Q (oddBin T) i).card:ℝ) ≤ ρ*oddBoxTop T i)
    (amp : ∀ q ∈ Q, |qW q| ≤ A)
    (me : ∀ j ∈ M.image (oddBin R), 0≤H j ∧
      (∑ m ∈ boxFiber M (oddBin R) j, |mW m|^2) ≤ (H j)^2*oddBoxTop R j) :
    spacingBill Q M qW mW (oddBin T) (oddBin R)
      (fun i j => lcmRectangle swap (oddBoxTop T i) (oddBoxTop R j)) Y ≤
      lcmGridBill swap T R Y L A ρ H (Q.image (oddBin T)) (M.image (oddBin R)) := by
  apply sum_le_sum; intro i hi; apply sum_le_sum; intro j hj
  have qu := imageTop qa hi
  have mv := imageTop ma hj
  have top (x : ℝ) (j : ℕ) (pos : 1≤oddBoxTop x j) : oddBoxTop x j ≤ x := by
    have x0 : 0≤x := by
      change 1 ≤ x/2^j at pos
      have h := (le_div_iff₀ (by positivity)).mp pos
      exact (by positivity : (0:ℝ)≤1*2^j).trans h
    exact div_le_self x0 (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
  have logs (x : ℝ) (j : ℕ) (pos : 1≤oddBoxTop x j) (bound : 1+Real.log (2*x+2)≤L) :
      1+Real.log (2*oddBoxTop x j+2)≤L := by
    have z := top x j pos
    exact (add_le_add le_rfl (Real.log_le_log (by linarith)
      (by linarith only [z]))).trans bound
  exact lcmRectangle_bound _ _ qW mW swap _ _ Y L A ρ _ qu mv yp lp ap rp (me j hj).1
    (geFiberBounds _ _ i qa) (geFiberBounds _ _ j ma) (logs _ i qu lq) (logs _ j mv lm)
    (qc i hi) (fun q hq => amp q (mem_filter.mp hq).1) (me j hj).2

theorem lcmGridValid (Q M : Finset ℕ) (swap : Bool) (T R : ℝ)
    (qa : ∀ q ∈ Q, 0 < q ∧ (q:ℝ)≤T) (ma : ∀ m ∈ M, 0 < m ∧ (m:ℝ)≤R)
    (i : ℕ) (hi : i ∈ Q.image (oddBin T)) (j : ℕ) (hj : j ∈ M.image (oddBin R)) :
    (lcmRectangle swap (oddBoxTop T i) (oddBoxTop R j)).valid
      (boxFiber Q (oddBin T) i) (boxFiber M (oddBin R) j) := by
  have qu := imageTop qa hi
  have mv := imageTop ma hj
  cases swap
  · exact ⟨by change 0 < oddBoxTop T i/2; linarith,by change 2*(oddBoxTop T i/2)≤oddBoxTop T i; linarith,
      geFiberFull _ _ _ qa,fun m hm => (ma m (mem_filter.mp hm).1).1⟩
  · exact ⟨by change 0 < oddBoxTop R j/2; linarith,by change 2*(oddBoxTop R j/2)≤oddBoxTop R j; linarith,
      geFiberFull _ _ _ ma,fun q hq => (qa q (mem_filter.mp hq).1).1⟩

#print axioms lcmGridSpacing
#print axioms lcmGridValid
end
end LegendreP2.Proofs.H28
