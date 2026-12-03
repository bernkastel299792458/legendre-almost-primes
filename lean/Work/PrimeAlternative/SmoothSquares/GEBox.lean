import PrimeAlternative.SmoothSquares.Grid
import PrimeAlternative.H28Source.FreqGEGrid
import S8.SmoothSpatial

namespace PrimeAlternative.SmoothSquares
open LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Real Finset Q6
open private complex_spacing inside from PrimeAlternative.SmoothSquares.Spacing
noncomputable section

theorem energy_rectangle (I J : Finset ℕ) (a b : ℕ→ℝ) {U V L A B X h : ℝ}
    (large : 100  ≤  U) (v1 : 1  ≤  V) (lp : 0  ≤  L) (ap : 0  ≤  A) (bp : 0  ≤  B) (xp : 0<X)
    (ib : ∀ i∈I,U/2<(i:ℝ) ∧ (i:ℝ)  ≤  U) (jb : ∀ j∈J,V/2<(j:ℝ) ∧ (j:ℝ)  ≤  V)
    (lv : 1+log (2*V+2)  ≤  L) (ei : ∑ i∈I,|a i|^2  ≤  A^2*U)
    (ej : ∑ j∈J,|b j|^2  ≤  B^2*V) :
    FrequencyMajorant I J (fun i=>|a i|) (fun j=>|b j|) X h
      (geEndpointBill (coeff U V L A B B (51/100)) X h).rate := by
  intro k kp y hy f g hf hg
  have u1 : 1  ≤  U := by linarith
  have up := zero_lt_one.trans_le u1
  have vp := zero_lt_one.trans_le v1
  have ky : 0<(k:ℝ)*y := mul_pos (Nat.cast_pos.mpr kp) (xp.trans_le hy.1)
  have jp (j : ℕ) (hj : j∈J) : 0<j := Nat.cast_pos.mp ((half_pos vp).trans (jb j hj).1)
  have eI : (∑ i∈I,|‖f i‖|^2)  ≤  A^2*U := by
    apply le_trans _ ei;apply sum_le_sum;intro i hi
    rw [abs_of_nonneg (norm_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hf i hi) _
  have eJ : (∑ j∈J,|‖g j‖|^2)  ≤  B^2*V := by
    apply le_trans _ ej;apply sum_le_sum;intro j hj
    rw [abs_of_nonneg (norm_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hg j hj) _
  have card : (J.card:ℝ)  ≤  V := (Nat.cast_le.mpr (card_le_card (inside v1 jb))).trans (fullBoxCount _ vp.le)
  have raw:=complex_spacing I J f g (u:=U/2) (r:=U) (half_pos up) (by linarith) ky (inside u1 ib) jp
  have priced:=geDyadicBox I J (fun i=>‖f i‖) (fun j=>‖g j‖) U V ((k:ℝ)*y) L A B B (51/100)
    up v1 ky lp (by norm_num) jb lv (fullBoxHalf _ large) eI eJ (boxFirstMoment _ _ _ _ vp.le bp card eJ)
  have z (i : Fin 4) : 0  ≤  coeff U V L A B B (51/100) i := by fin_cases i <;> dsimp [coeff] <;> positivity
  apply (raw.trans priced).trans
  rw [geRootMonomials _ _ _ _ _ _ _ _ up vp ky lp ap bp bp (by norm_num),expand _ _ _ _ _ _ _ _ ky]
  exact lcmEndpointRate _ _ _ _ _ kp xp hy.1 hy.2 z

def energyGrid (I J : Finset ℕ) (T R X h L l s : ℝ) (A B : ℕ→ℝ) :=
  ∑ i∈I,∑ j∈J,
    let U:=oddBoxTop T i
    let V:=oddBoxTop R j
    boxCharge (geEndpointBill (coeff U V L (A i) (B j) (B j) (51/100)) X h) U V l s

theorem energy_lattice (Q M : Finset ℕ) (qw mw : ℕ→ℝ) {T R x len c δ θ L : ℝ}
    (A B : ℕ→ℝ) (tp : 0<T) (rp : 0<R) (xp : 0<x) (hp : 0<len) (cp : 0<c)
    (dp : 0<δ) (dh : δ  ≤  1/2) (lp : 0  ≤  L)
    (qa : ∀ i ∈ Q, 0 < i ∧ (i:ℝ) ≤ T) (ma : ∀ i ∈ M, 0 < i ∧ (i:ℝ) ≤ R) (big : ∀q∈Q,100 ≤ (q:ℝ))
    (ml : 1+log (2*R+2)  ≤  L) (pa : ∀i, 0  ≤  A i) (pb : ∀j, 0  ≤  B j)
    (qe : ∀i∈Q.image (oddBin T),
      (∑q∈boxFiber Q (oddBin T) i,|qw q|^2)  ≤  (A i)^2*oddBoxTop T i)
    (me : ∀j∈M.image (oddBin R),
      (∑m∈boxFiber M (oddBin R) j,|mw m|^2)  ≤  (B j)^2*oddBoxTop R j) :
    |boxLattice Q M qw mw x len c θ δ|  ≤  2*energyGrid (Q.image (oddBin T)) (M.image (oddBin R))
      T R (x/c) (len/c) L ((1-δ)*len/c) (δ*len/c) A B := by
  let I:=Q.image (oddBin T)
  let J:=M.image (oddBin R)
  let box:ℕ×ℕ→FourierBox:=fun p=>ClosedCusp.geBox Q M T R p.1 p.2 tp rp qa ma
  let C:ℕ×ℕ→Fin 4→ℝ:=fun p=>coeff (oddBoxTop T p.1) (oddBoxTop R p.2) L (A p.1) (B p.2) (B p.2) (51/100)
  let E:ℕ×ℕ→FrequencyEnvelope:=fun p=>geEndpointBill (C p) (x/c) (len/c)
  have freq (p) (pm : p∈I×ˢJ) : FrequencyMajorant (box p).left (box p).right
      (fun q=>|qw q|) (fun m=>|mw m|) (x/c) (len/c) (E p).rate := by
    have ⟨hi,hj⟩ := mem_product.mp pm
    have tall : 100  ≤  oddBoxTop T p.1 := by
      obtain ⟨q,hq,e⟩ := mem_image.mp hi
      exact (big q hq).trans (geFiberBounds _ _ _ qa q (mem_filter.mpr ⟨hq,e⟩)).2
    have v : 0<oddBoxTop R p.2 := div_pos rp (by positivity)
    have low : oddBoxTop R p.2  ≤  R := div_le_self rp.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    have lv : log (2*oddBoxTop R p.2+2)  ≤  log (2*R+2) := log_le_log (by positivity) (by linarith only [low])
    exact energy_rectangle _ _ qw mw tall (imageTop ma hj) lp (pa _) (pb _) (div_pos xp cp)
      (geFiberBounds _ _ _ qa) (geFiberBounds _ _ _ ma) ((add_le_add le_rfl lv).trans ml) (qe _ hi) (me _ hj)
  have sums (p) (pm : p∈I×ˢJ) := by
    have ⟨hi,hj⟩ := mem_product.mp pm
    have up : 0<oddBoxTop T p.1 := div_pos tp (by positivity)
    have vp : 0<oddBoxTop R p.2 := div_pos rp (by positivity)
    have aa := pa p.1
    have bb := pb p.2
    have z (i) : 0 ≤ C p i := by fin_cases i <;> dsimp [C,coeff] <;> positivity
    have E0 : 0 ≤ (E p).flat ∧ 0 ≤ (E p).inverse ∧ 0 ≤ (E p).fourth :=
      ⟨add_nonneg (z 0) (z 1),div_nonneg (z 2) (sqrt_nonneg _),mul_nonneg (z 3) (Real.rpow_nonneg (by positivity) _)⟩
    exact charge (box p) (E p) (l:=(1-δ)*len/c) (s:=δ*len/c) rfl rfl (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hp.le) cp.le) E0
  apply (boxLattice_boxes Q M qw mw x len c θ δ cp dp (by linarith) hp (I×ˢJ) box
    (fun p=>(E p).rate) (fun F _=>by rw [sum_product];exact dyadPartition _ _ _ _ _) freq
    (fun p pm=>(sums p pm).1)).trans
  rw [energyGrid,mul_sum,sum_product]
  apply sum_le_sum
  intro i hi
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left (sums (i,j) (mem_product.mpr ⟨hi,hj⟩)).2 (by norm_num)
#print axioms energy_lattice
end
end PrimeAlternative.SmoothSquares

