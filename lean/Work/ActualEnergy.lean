import AllEndpoints
import LegendreP2.Proofs.G12.OptimalSquare
import LegendreP2.Proofs.G12.Support

/-! Baseline squared axis norms for the actual registered Selberg weights. -/
namespace ClosedCusp.AllEndpoints
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs G28 H28 Finset Real
open scoped BigOperators
noncomputable section

def primes (n : ℕ) (k : Fin 17) := blockPrimes Block16.row n (job k).block
def w (n g e : ℕ) (k : Fin 17) (u : ℕ) := selbergCoeff (support n k) (g*e*u)
def a (n : ℕ) (k : Fin 17) := squareWeight Block16.row n (share k)

theorem radii_ordered : ∀ k : Fin 17, 0 < rad k ∧ rad k ≤ (job k).block.lo := by decide +kernel

theorem radius_enclosure (n : ℕ) (k : Fin 17) (onRow : Block16.row.Contains (logX n)) :
    1 < radius n k ∧ radius n k ≤ Block16.row.cut n (job k).block.lo := by
  have low : (226:ℝ) ≤ logX n := by exact_mod_cast onRow.1
  have τ : 0 < (Block16.row.tau:ℝ) := by change 0 < ((13/25:ℚ):ℝ); norm_num
  have L : 0 < logX n := by linarith
  have pos : 0 < (rad k:ℝ) := by exact_mod_cast (radii_ordered k).1
  have le : (rad k:ℝ) ≤ (job k).block.lo := by exact_mod_cast (radii_ordered k).2
  unfold radius
  rw [Block16.cutExp, Block16.cutExp]
  exact ⟨Real.one_lt_exp_iff.mpr (by positivity),Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left le (by positivity))⟩

theorem actual_injective (n g e : ℕ) (k : Fin 17) (onRow : Block16.row.Contains (logX n)) :
    Set.InjOn (fun z : ℕ × ℕ => z.1*z.2) (primes n k ×ˢ J n g e k : Finset (ℕ×ℕ)) := by
  apply geProductInj (primes n k) (radius n k) (radius n k) _ g e
  intro q hq
  exact ⟨(Nat.mem_primesBelow.mp (mem_filter.mp hq).1).2, (radius_enclosure n k onRow).2.trans (mem_filter.mp hq).2⟩

theorem abs_w_le (n g e : ℕ) (k : Fin 17) (onRow : Block16.row.Contains (logX n)) :
    ∀ v ∈ J n g e k, |w n g e k v| ≤ 1 := by
  intro v hv
  have closed := G12.support_divClosed (C := radius n k) (radius_enclosure n k onRow).1
  exact (G12.optimal_square _ closed).2.1 _ (mem_filter.mp hv).2

private theorem mass_le (S : Finset ℕ) (f : ℕ → ℝ) (top : ℝ) (ht : 0 ≤ top)
    (up : ∀ v ∈ S, 0 < v ∧ (v:ℝ) ≤ top) (unit : ∀ v ∈ S, |f v| ≤ 1) :
    (∑ v ∈ S, (f v)^2) ≤ top := by
  have hcard : S ⊆ Icc 1 ⌊top⌋₊ := fun v hv => mem_Icc.mpr ⟨(up v hv).1, Nat.le_floor (up v hv).2⟩
  calc
    _ ≤ ∑ _ ∈ S, (1:ℝ) := by
      apply sum_le_sum
      intro v hv
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg (f v)) (unit v hv) 2
    _ = (S.card:ℝ) := by simp
    _ ≤ ((Icc 1 ⌊top⌋₊).card:ℝ) := by exact_mod_cast card_le_card hcard
    _ ≤ top := by simpa using Nat.floor_le ht

theorem actual_right_energy (n g e i j : ℕ) (k : Fin 17) (onRow : Block16.row.Contains (logX n))
    (hg : 0 < g) (he : 0 < e) :
    (∑ v ∈ (box n g e i j k hg he).right, (w n g e k v)^2) ≤ oddBoxTop (radius n k/(g*e:ℝ)) j := by
  apply mass_le _ _ _ (by have := radius_pos n k; unfold oddBoxTop; positivity)
  · intro v hv
    exact ⟨((axes n g e k hg he).1 _ (mem_filter.mp hv).1).1, ((box n g e i j k hg he).v_mem v hv).2⟩
  · exact fun v hv => abs_w_le n g e k onRow v (mem_filter.mp hv).1

theorem actual_left_energy (n g e i j : ℕ) (k : Fin 17) (onRow : Block16.row.Contains (logX n))
    (hg : 0 < g) (he : 0 < e) :
    (∑ m ∈ (box n g e i j k hg he).left, (productWeight (primes n k) (J n g e k) (a n k) (w n g e k) m)^2) ≤
    oddBoxTop (T n k*radius n k/(g*e:ℝ)) i * (∑ q ∈ primes n k, (a n k q)^2/q) := by
  let U := T n k*radius n k/(g*e:ℝ)
  let top := oddBoxTop U i
  have ht : 0 < top := by dsimp [top,U,oddBoxTop]; have := T_pos n k; have := radius_pos n k; positivity
  change (∑ m ∈ (productAxis (primes n k) (J n g e k)).filter (fun m => oddBin U m = i), _) ≤ top*_
  rw [productEnergy _ _ _ _ (actual_injective n g e k onRow), mul_sum]
  apply sum_le_sum
  intro q hq
  have hq' : 0 < q := (Nat.mem_primesBelow.mp (mem_filter.mp hq).1).2.pos
  have qr : 0 < (q:ℝ) := by exact_mod_cast hq'
  have inner : (∑ u ∈ (J n g e k).filter (fun u => oddBin U (q*u) = i), (w n g e k u)^2) ≤ top/q := by
    apply mass_le _ _ _ (by positivity)
    · intro u hu
      obtain ⟨h0,hd⟩ := mem_filter.mp hu
      have hu' := ((axes n g e k hg he).1 u h0).1
      have pair : q*u ∈ I n g e k := mem_image.mpr ⟨(q,u),mem_product.mpr ⟨hq,h0⟩,rfl⟩
      have cell : q*u ∈ (box n g e i j k hg he).left := mem_filter.mpr ⟨pair,hd⟩
      have bound := ((box n g e i j k hg he).u_mem _ cell).2
      change ((q*u:ℕ):ℝ) ≤ top at bound
      exact ⟨hu', (le_div_iff₀ qr).mpr (by simpa only [Nat.cast_mul,mul_comm (u:ℝ)] using bound)⟩
    · exact fun u hu => abs_w_le n g e k onRow u (mem_filter.mp hu).1
  calc
    _ ≤ (a n k q)^2*(top/q) := mul_le_mul_of_nonneg_left inner (sq_nonneg _)
    _ = _ := by ring

#print axioms actual_right_energy
#print axioms actual_left_energy
end
end ClosedCusp.AllEndpoints
