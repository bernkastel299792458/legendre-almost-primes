import PrimeAlternative.SmoothSquares.Series
import GEWeights
import LegendreP2.Proofs.Q6.SmoothBlocks

namespace PrimeAlternative.SmoothSquares
open LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Q6 Real Finset
noncomputable section

theorem dyadPartition (Q M : Finset ℕ) (qi mi : ℕ→ℕ) (F : ℕ→ℕ→ℝ) :
    (∑ q∈Q,∑ m∈M,F q m)=∑ i∈Q.image qi,∑ j∈M.image mi,
      ∑ q∈boxFiber Q qi i,∑ m∈boxFiber M mi j,F q m := by
  classical
  unfold boxFiber
  rw [←sum_fiberwise_of_maps_to (fun i hi=>mem_image_of_mem qi hi) (fun u=> ∑ v∈M,F u v)]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro q _
  exact (sum_fiberwise_of_maps_to (fun m hm=>mem_image_of_mem mi hm) (F q)).symm

theorem imageTop {S : Finset ℕ} {T : ℝ} (ax : ∀ n∈S,0<n ∧ (n:ℝ)≤T)
    {j : ℕ} (hj : j∈S.image (oddBin T)) : 1≤oddBoxTop T j := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
  have ⟨pos,hi⟩ := ax n hn
  exact (by exact_mod_cast pos : (1:ℝ) ≤ n).trans (oddBin_mem T n pos hi).2

def gridBill (sw : Bool) (T R X len L A ρ l s : ℝ) (H : ℕ→ℝ) (I J : Finset ℕ) :=
  ∑ i∈I,∑ j∈J,
    let U:=oddBoxTop T i
    let V:=oddBoxTop R j
    boxCharge (geEndpointBill (rectCoeff sw U V L A ρ (H j)) X len) U V l s

theorem lattice (Q M : Finset ℕ) (qw mw : ℕ→ℝ) (sw : Bool) {T R x len c δ θ L A ρ : ℝ}
    (H : ℕ→ℝ) (tp : 0<T) (rp : 0<R) (xp : 0<x) (hp : 0<len) (cp : 0<c)
    (dp : 0<δ) (dh : δ≤1/2) (lp : 0≤L) (ap : 0≤A) (sp : 0≤ρ)
    (qa : ∀ i ∈ Q, 0 < i ∧ (i:ℝ)≤T) (ma : ∀ i ∈ M, 0 < i ∧ (i:ℝ)≤R)
    (ql : 1+log (2*T+2)≤L) (ml : 1+log (2*R+2)≤L)
    (qm : ∀ i ∈ Q.image (oddBin T),((boxFiber Q (oddBin T) i).card:ℝ)≤ρ*oddBoxTop T i)
    (am : ∀ q ∈ Q, |qw q|≤A) (me : ∀ j ∈ M.image (oddBin R),0≤H j ∧
      (∑m∈boxFiber M (oddBin R) j,|mw m|^2)≤(H j)^2*oddBoxTop R j) :
    |boxLattice Q M qw mw x len c θ δ| ≤
      2*gridBill sw T R (x/c) (len/c) L A ρ ((1-δ)*len/c) (δ*len/c) H
        (Q.image (oddBin T)) (M.image (oddBin R)) := by
  let I:=Q.image (oddBin T)
  let J:=M.image (oddBin R)
  let box:ℕ×ℕ→FourierBox:=fun p=>ClosedCusp.geBox Q M T R p.1 p.2 tp rp qa ma
  let C:ℕ×ℕ→Fin 4→ℝ:=fun p=>rectCoeff sw (oddBoxTop T p.1) (oddBoxTop R p.2) L A ρ (H p.2)
  let E:ℕ×ℕ→FrequencyEnvelope:=fun p=>geEndpointBill (C p) (x/c) (len/c)
  have logs (v : ℝ) (j : ℕ) (vp : 0<v) (b : 1+log (2*v+2)≤L) :
      1+log (2*oddBoxTop v j+2)≤L := by
    have t : oddBoxTop v j ≤ v := div_le_self vp.le (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
    have z : 0<oddBoxTop v j := div_pos vp (by positivity)
    have ll : log (2*oddBoxTop v j+2) ≤ log (2*v+2) := Real.log_le_log (by positivity) (by linarith only [t])
    exact (add_le_add le_rfl ll).trans b
  have freq (p) (pm : p∈I×ˢJ) : FrequencyMajorant (box p).left (box p).right
      (fun q=>|qw q|) (fun m=>|mw m|) (x/c) (len/c) (E p).rate := by
    have ⟨hi,hj⟩ := mem_product.mp pm
    exact rectangle sw _ _ qw mw (imageTop qa hi) (imageTop ma hj) lp ap sp (me _ hj).1 (div_pos xp cp)
      (geFiberBounds _ _ _ qa) (geFiberBounds _ _ _ ma) (logs _ _ tp ql) (logs _ _ rp ml)
      (qm _ hi) (fun q h=>am q (mem_filter.mp h).1) (me _ hj).2
  have sums (p) (pm : p∈I×ˢJ) := by
    have ⟨hi,hj⟩ := mem_product.mp pm
    have z (i) : 0≤C p i := rect_nonneg sw (zero_le_one.trans (imageTop qa hi))
      (zero_le_one.trans (imageTop ma hj)) lp ap sp (me _ hj).1 i
    have E0 : 0≤(E p).flat ∧ 0≤(E p).inverse ∧ 0≤(E p).fourth :=
      ⟨add_nonneg (z 0) (z 1),div_nonneg (z 2) (sqrt_nonneg _),
       mul_nonneg (z 3) (Real.rpow_nonneg (by positivity) _)⟩
    exact charge (box p) (E p) (l:=(1-δ)*len/c) (s:=δ*len/c) rfl rfl (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hp.le) cp.le) E0
  apply (boxLattice_boxes Q M qw mw x len c θ δ cp dp (by linarith) hp (I×ˢJ) box
    (fun p=>(E p).rate) (fun F _=>by rw [sum_product];exact dyadPartition _ _ _ _ _) freq
    (fun p pm=>(sums p pm).1)).trans
  rw [gridBill,mul_sum,sum_product]
  apply sum_le_sum
  intro i hi
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left (sums (i,j) (mem_product.mpr ⟨hi,hj⟩)).2 (by norm_num)

#print axioms lattice
end
end PrimeAlternative.SmoothSquares


