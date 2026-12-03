import LegendreP2.Proofs.H28.Interfaces
import LegendreP2.Proofs.G28.SpectrumMass

/-! S7 FOURIER_PROOF §3. Both choices of outer axis in the weighted
spacing inequality. The signed and absolute Vaaler inputs have the
same dyadic second moment and shifted pair sums. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 Finset
noncomputable section

def spacingNorm (I J : Finset ℕ) (a b : ℕ → ℝ) (u r y : ℝ) : ℝ :=
  Real.sqrt ((∑ i ∈ I, |a i|^2) *
    ∑ v ∈ J, ∑ w ∈ J, |b v| * |b w| *
      (if v = w then ((fullAxis u r).card:ℝ)
       else spacingPrice u r (y*|(v:ℝ)⁻¹-(w:ℝ)⁻¹|)))

theorem singleSpacing (I J : Finset ℕ) (a b : ℕ → ℝ) (u r y : ℝ)
    (hu : 0 < u) (hr : 2*u ≤ r) (hy : 0 < y) (axis : I ⊆ fullAxis u r)
    (positive : ∀ v ∈ J, 0 < v) (absolute : Bool) :
    ‖singleSum I J (fun i => (transformWeight absolute a i:ℂ))
      (fun j => (transformWeight absolute b j:ℂ)) y‖ ≤ spacingNorm I J a b u r y := by
  have es := fourier.weighted u r y I J (fun i => (transformWeight absolute a i:ℂ))
    (fun j => (transformWeight absolute b j:ℂ)) hu hr hy axis positive
  apply Real.le_sqrt_of_sq_le
  cases absolute <;> simpa [transformWeight] using es

def boxFiber (I : Finset ℕ) (key : ℕ → ℕ) (h : ℕ) := I.filter (fun i => key i = h)

private theorem regroup (I J : Finset ℕ) (a b : ℕ → ℂ) (y : ℝ) (ikey jkey : ℕ → ℕ) :
    singleSum I J a b y = ∑ h ∈ I.image ikey, ∑ t ∈ J.image jkey,
      singleSum (boxFiber I ikey h) (boxFiber J jkey t) a b y := by
  classical
  unfold singleSum boxFiber
  rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem ikey hi)
    (fun u => ∑ v ∈ J, a u*b v*fourierE (y/((u:ℝ)*v)))]
  apply sum_congr rfl
  intro h _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact (sum_fiberwise_of_maps_to (fun v hv => mem_image_of_mem jkey hv)
    (fun v => a i*b v*fourierE (y/((i:ℝ)*v)))).symm

theorem singleSwap (I J : Finset ℕ) (a b : ℕ → ℂ) (y : ℝ) :
    singleSum I J a b y = singleSum J I b a y := by
  unfold singleSum
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [mul_comm (a i) (b j), mul_comm (i:ℝ) (j:ℝ)]

structure SpacingBox where
  innerSwapped : Bool
  lo : ℝ
  hi : ℝ

def SpacingBox.valid (c : SpacingBox) (I J : Finset ℕ) : Prop :=
  0 < c.lo ∧ 2*c.lo ≤ c.hi ∧
  if c.innerSwapped then J ⊆ fullAxis c.lo c.hi ∧ ∀ i ∈ I, 0 < i
  else I ⊆ fullAxis c.lo c.hi ∧ ∀ j ∈ J, 0 < j

def SpacingBox.cost (c : SpacingBox) (I J : Finset ℕ) (a b : ℕ → ℝ) (y : ℝ) :=
  if c.innerSwapped then spacingNorm J I b a c.lo c.hi y
  else spacingNorm I J a b c.lo c.hi y

def spacingBill (I J : Finset ℕ) (a b : ℕ → ℝ) (ikey jkey : ℕ → ℕ)
    (C : ℕ → ℕ → SpacingBox) (y : ℝ) :=
  ∑ h ∈ I.image ikey, ∑ t ∈ J.image jkey, (C h t).cost
    (boxFiber I ikey h) (boxFiber J jkey t) a b y

theorem spacingGrid (I J : Finset ℕ) (a b : ℕ → ℝ) (y : ℝ) (positive : 0 < y)
    (ikey jkey : ℕ → ℕ) (C : ℕ → ℕ → SpacingBox)
    (cells : ∀ h ∈ I.image ikey, ∀ t ∈ J.image jkey, (C h t).valid
      (boxFiber I ikey h) (boxFiber J jkey t)) (absolute : Bool) :
    ‖singleSum I J (fun i => (transformWeight absolute a i:ℂ))
        (fun j => (transformWeight absolute b j:ℂ)) y‖ ≤ spacingBill I J a b ikey jkey C y := by
  rw [regroup _ _ _ _ _ ikey jkey]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro h hh
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro t ht
  obtain ⟨hu,hr,ax⟩ := cells h hh t ht
  cases ori : (C h t).innerSwapped
  · simp only [ori, Bool.false_eq_true, ite_false] at ax
    simpa only [SpacingBox.cost,ori,Bool.false_eq_true,ite_false] using
      singleSpacing _ _ a b _ _ _ hu hr positive ax.1 ax.2 absolute
  · simp only [ori,ite_true] at ax
    rw [singleSwap]
    simpa only [SpacingBox.cost,ori,ite_true] using
      singleSpacing _ _ b a _ _ _ hu hr positive ax.1 ax.2 absolute

#print axioms singleSpacing
#print axioms spacingGrid
end
end LegendreP2.Proofs.H28
