import LegendreP2.Proofs.G27.RosserHardBox

/-! S7 FOURIER_PROOF §4. Pay the short denominators once and sum the odd
box majorants over the nonempty dyadic ranges. The resulting scalar price
is independent of the tags used to meet the Rosser density bound. -/

noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

def denTop (cap : ℝ) (j : ℕ) : ℝ := cap / 2^j

def largeShells (cap : ℝ) : Finset ℕ := by
  classical
  exact (range (Nat.log 2 ⌊cap⌋₊ + 1)).filter fun j => 128 ≤ denTop cap j

def shellPrice (U V : ℝ) (N n K : ℕ) : ℝ :=
  let C : ℝ := (oddAxis U).card
  let a := C/U
  let b := (N:ℝ)/V
  max 0 (C*N/(K+1:ℝ) + 2*∑ k ∈ Icc 1 K,
    oddBoxPrice U V a b a (1+Real.log V) (k*((n:ℝ)^2/2)) (k*((n:ℝ)^2/2+n)) *
    hardPrice K k n ((U/2)*(V/2)))

def treeShellPrice (cap V : ℝ) (N n K : ℕ) : ℝ :=
  128*N + ∑ j ∈ largeShells cap, shellPrice (denTop cap j) V N n K

private theorem abs_lattice (n d p : ℕ) :
    |latticeError ((n:ℝ)^2) (2*n) (2*((p:ℝ)*d)) (-(1/2)) 0| ≤ 1 := by
  unfold latticeError
  simp only [ite_true]
  generalize (n:ℝ)^2/(2*(p*d)) + -(1/2) = u
  generalize ((n:ℝ)^2+2*n)/(2*(p*d)) + -(1/2) = v
  apply abs_le.mpr
  constructor <;> linarith [Int.fract_nonneg u, Int.fract_lt_one u,
    Int.fract_nonneg v, Int.fract_lt_one v]

private theorem shell_index {cap : ℝ} {d : ℕ} (hp : 0 < d) (hc : (d:ℝ) ≤ cap) :
    denShell cap d ≤ Nat.log 2 ⌊cap⌋₊ := by
  apply Nat.le_log_of_pow_le (by decide)
  apply Nat.le_floor
  push_cast
  have h := (denShell_spec hp hc).2
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hp
  simpa only [one_mul] using (le_div_iff₀ (by positivity)).mp (h1.trans h)

private theorem mem_odd_axis {d : ℕ} {U : ℝ} (hU : 0 ≤ U)
    (h : U/2 < (d:ℝ) ∧ (d:ℝ) ≤ U) (ho : Odd d) : d ∈ oddAxis U :=
  mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr h.1,
    (Nat.le_floor_iff hU).mpr h.2⟩,ho⟩

theorem treeShell_abs_bound (f : FourierAPI) (side : TreeSide) (b : ℝ) (t : ℕ → ℝ)
    (Y cap V : ℝ) (J : Finset ℕ) (n K : ℕ) (hn : 0 < n) (hK : 1 ≤ K)
    (hv : 2 ≤ V) (hj : J ⊆ oddAxis V) (hc : ModulusCap side t b Y cap) :
    |∑ p ∈ J, treeLatticeError side n 0 p b t Y| ≤ treeShellPrice cap V J.card n K := by
  classical
  let D := treeDenominators side b t Y
  let w := treeWeight side t Y
  let big (d : ℕ) := 128 ≤ denTop cap (denShell cap d)
  let A := D.filter big
  let B := D.filter (fun d => ¬ big d)
  have memD {d : ℕ} (hd : d ∈ D) :
      0 < d ∧ Odd d ∧ (d:ℝ) ≤ cap ∧ |w d| = 1 := treeDen_mem hc hd
  have partition : hardTreeSum D J w n = hardTreeSum A J w n + hardTreeSum B J w n := by
    exact (sum_filter_add_sum_filter_not D big _).symm
  have hbcard : B.card ≤ 128 := by
    apply (card_le_card (show B ⊆ range 128 from ?_)).trans (by simp)
    intro d hd
    obtain ⟨hD, hs⟩ := mem_filter.mp hd
    obtain ⟨hpos, _, hcap, _⟩ := memD hD
    have hdt := (denShell_spec hpos hcap).2
    change ¬ 128 ≤ cap/2^(denShell cap d) at hs
    apply mem_range.mpr
    exact_mod_cast hdt.trans_lt (lt_of_not_ge hs)
  have hsmall : |hardTreeSum B J w n| ≤ 128*(J.card:ℝ) := by
    calc
      _ ≤ ∑ _d ∈ B, ∑ _p ∈ J, (1:ℝ) := by
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro d hd
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro p hp
        have h := (memD (mem_filter.mp hd).1).2.2.2
        rw [abs_mul, show |w d|=1 from h, one_mul]
        exact abs_lattice _ _ _
      _ = (B.card:ℝ)*J.card := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hbcard) (Nat.cast_nonneg _)
  have hjix : A.image (denShell cap) ⊆ largeShells cap := by
    intro j hj'
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hj'
    obtain ⟨hD, hbig⟩ := mem_filter.mp hd
    obtain ⟨hp, _, hcap, _⟩ := memD hD
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (shell_index hp hcap)),hbig⟩
  have hlarge : |hardTreeSum A J w n| ≤ ∑ j ∈ largeShells cap,
      shellPrice (denTop cap j) V J.card n K := by
    rw [hardTreeSum_split A J cap]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hjix (fun j _ _ => le_max_left _ _))
    apply sum_le_sum
    intro j hj'
    let U := denTop cap j
    let I := denSlice A cap j
    have hu128 : 128 ≤ U := (mem_filter.mp (hjix hj')).2
    have hu : 0 < U := by linarith
    have hv' : 0 < V := by linarith
    have hi : I ⊆ oddAxis U := by
      intro d hd
      obtain ⟨hdA, hdj⟩ := mem_filter.mp hd
      obtain ⟨hp,ho,hcap,_⟩ := memD (mem_filter.mp hdA).1
      have hdt := denShell_spec hp hcap
      dsimp only at hdt
      rw [hdj] at hdt
      exact mem_odd_axis hu.le hdt ho
    let C : ℝ := (oddAxis U).card
    have hC : 0 ≤ C := Nat.cast_nonneg _
    have hCa : (C/U)*U=C := div_mul_cancel₀ _ hu.ne'
    have hJb : ((J.card:ℝ)/V)*V=J.card := div_mul_cancel₀ _ hv'.ne'
    have hI : (I.card:ℝ) ≤ C := Nat.cast_le.mpr (card_le_card hi)
    have hw : ∀ d ∈ I, |w d| = 1 := fun d hd =>
      (memD (mem_filter.mp (mem_filter.mp hd).1).1).2.2.2
    have hbox := hardTreeBox_bound f U V (C/U) (J.card/V) (C/U) (1+Real.log V) I J n K w
      (by linarith) hv hn hK (by positivity) (by positivity) (by positivity) hi hj
      (by rwa [hCa]) hJb.ge hCa.ge le_rfl (fun d hd => (hw d hd).le)
    apply hbox.trans
    apply le_trans _ (le_max_right _ _)
    apply add_le_add _ le_rfl
    have hs : (∑ d ∈ I, |w d|) ≤ C := by
      rw [sum_congr rfl hw]
      simpa using hI
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))
      (by positivity)
  rw [hardTreeSum_eq side b t Y n J]
  change |hardTreeSum D J w n| ≤ _
  rw [partition]
  apply (abs_add_le _ _).trans
  unfold treeShellPrice
  linarith only [hsmall,hlarge]

end LegendreP2.Proofs.G27
