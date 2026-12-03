import ActualEnergy
import MaskHeads
import LegendreP2.Proofs.H28.RayGram

/-! Physical 210-wheel mean square bounds for both Selberg axes, against
the original priority row and its true coefficients. -/
namespace ClosedCusp.AllEndpoints
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs G28 H28 Finset Real
open scoped BigOperators
noncomputable section

def gramFloor (k : Fin 17) : ℝ :=
  let t := (Block16.row.tau:ℝ)*226*rad k
  t + fixedGramIntercept t

theorem gram_enclosure (n : ℕ) (k : Fin 17) (onRow : Block16.row.Contains (logX n)) :
    0 < gramFloor k ∧ gramFloor k ≤ gram (support n k) := by
  have lo : (226:ℝ) ≤ logX n := by exact_mod_cast onRow.1
  have τ : 0 < (Block16.row.tau:ℝ) := by change 0 < ((13/25:ℚ):ℝ); norm_num
  have hr : 0 < (rad k:ℝ) := by exact_mod_cast (radii_ordered k).1
  let t := (Block16.row.tau:ℝ)*226*rad k
  let x := (Block16.row.tau:ℝ)*logX n*rad k
  have ht : 0 < t := by dsimp [t]; positivity
  have hx : t ≤ x := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lo τ.le) hr.le
  have plus : 0 ≤ fixedGramIntercept t := le_max_left ..
  have hb := fullGramRay t x ht.le hx
  constructor
  · exact add_pos_of_pos_of_nonneg ht plus
  · unfold support radius
    rw [Block16.cutExp]
    exact (add_le_add_left hx _).trans hb

def maskRate (z j : ℕ) : ℝ := ((z:ℝ)/z.totient)^2 * ((Masked.capNum (z.gcd 210) j / axisScale : ℚ):ℝ) * 1.0715

private theorem rate_nonneg (z j : ℕ) (hj : j<4) : 0 ≤ maskRate z j := by
  have tab := (by decide +kernel : ∀ d ∈ (210:ℕ).divisors, ∀ i ∈ Finset.range 4, 0 ≤ Masked.capNum d i)
    (z.gcd 210) (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right .., by decide⟩) j (mem_range.mpr hj)
  unfold maskRate
  have cp : (0:ℝ) ≤ ((Masked.capNum (z.gcd 210) j / axisScale:ℚ):ℝ) := by
    exact_mod_cast div_nonneg tab (by norm_num : (0:ℚ) ≤ axisScale)
  positivity

private theorem energy_on (n : ℕ) (k : Fin 17) (onRow : Block16.row.Contains (logX n))
    (z j : ℕ) (hj : j<4) (S : Finset ℕ) (top : ℝ) (ht : 0 ≤ top)
    (loc : ∀ u ∈ S, z*u ∈ support n k ∧ radius n k ≤ ((z*u:ℕ):ℝ)*(2:ℝ)^(j+1) ∧ (u:ℝ) ≤ top) :
    (gramFloor k)^2*(∑ u ∈ S, (selbergCoeff (support n k) (z*u))^2) ≤ maskRate z j * top := by
  have h := Masked.receipt (z.gcd 210) j (Nat.gcd_dvd_right ..) hj
    (radius n k) (radius n k) z ⌊top⌋₊ S (radius_enclosure n k onRow).1 rfl
    (fun u hu => ⟨(loc u hu).1,(by simpa only [Nat.cast_pow,Nat.cast_ofNat] using (loc u hu).2.1),Nat.le_floor (loc u hu).2.2⟩)
  have G := gram_enclosure n k onRow
  have mono := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ G.1.le G.2 2)
    (Finset.sum_nonneg (s:=S) (f:=fun u => (selbergCoeff (support n k) (z*u))^2) (fun u _ => sq_nonneg _))
  apply mono.trans
  apply h.trans
  exact (by simpa only [maskRate,mul_assoc] using mul_le_mul_of_nonneg_left (Nat.floor_le ht) (rate_nonneg z j hj))

theorem masked_right_energy (n g e i j : ℕ) (k : Fin 17) (onRow : Block16.row.Contains (logX n))
    (hg : 0 < g) (he : 0 < e) (hj : j<4) :
    (gramFloor k)^2*(∑ v ∈ (box n g e i j k hg he).right, (w n g e k v)^2) ≤
      maskRate (g*e) j * oddBoxTop (radius n k/(g*e:ℝ)) j := by
  apply energy_on n k onRow (g*e) j hj _ _ (by have := radius_pos n k; unfold oddBoxTop; positivity)
  intro v hv
  have axis := (axes n g e k hg he).1
  have loc := geFiberBounds (J n g e k) (radius n k/(g*e:ℝ)) j axis v hv
  have l : oddBoxTop ((1:ℝ)*radius n k/(g*e:ℕ)) j/2 < ((1*v:ℕ):ℝ) := by simpa only [one_mul,Nat.cast_mul] using loc.1
  exact ⟨(mem_filter.mp (mem_filter.mp hv).1).2,geOuterCut hg he (by norm_num : (0:ℝ)<1) (by norm_num) l,loc.2⟩

theorem masked_left_energy (n g e i j : ℕ) (k : Fin 17) (onRow : Block16.row.Contains (logX n))
    (hg : 0 < g) (he : 0 < e) (hi : i<4) :
    (gramFloor k)^2*(∑ m ∈ (box n g e i j k hg he).left,
      (productWeight (primes n k) (J n g e k) (a n k) (w n g e k) m)^2) ≤
    maskRate (g*e) i * oddBoxTop (T n k*radius n k/(g*e:ℝ)) i *
      (∑ q ∈ primes n k, (a n k q)^2/q) := by
  let U := T n k*radius n k/(g*e:ℝ)
  let top := oddBoxTop U i
  have ht : 0 < top := by dsimp [top,U,oddBoxTop]; have := T_pos n k; have := radius_pos n k; positivity
  change _ * (∑ m ∈ (productAxis (primes n k) (J n g e k)).filter (fun m => oddBin U m=i), _) ≤ maskRate (g*e) i*top*_
  rw [productEnergy _ _ _ _ (actual_injective n g e k onRow), mul_sum, mul_sum]
  apply sum_le_sum
  intro q hq
  have hq' : 0 < q := (Nat.mem_primesBelow.mp (mem_filter.mp hq).1).2.pos
  have qr : 0 < (q:ℝ) := by exact_mod_cast hq'
  have qT : (q:ℝ) ≤ T n k := (Nat.lt_ceil.mp (Nat.mem_primesBelow.mp (mem_filter.mp hq).1).1).le
  have inner := energy_on n k onRow (g*e) i hi ((J n g e k).filter (fun u => oddBin U (q*u)=i)) (top/q) (by positivity)
  have bound := inner (by
    intro u hu
    obtain ⟨h0,hd⟩ := mem_filter.mp hu
    have pair : q*u ∈ I n g e k := mem_image.mpr ⟨(q,u),mem_product.mpr ⟨hq,h0⟩,rfl⟩
    have loc := geFiberBounds (I n g e k) U i (axes n g e k hg he).2 (q*u) (mem_filter.mpr ⟨pair,hd⟩)
    have low := geOuterCut hg he (T_pos n k) qT (by simpa only [Nat.cast_mul] using loc.1)
    refine ⟨(mem_filter.mp h0).2,low, (le_div_iff₀ qr).mpr ?_⟩
    simpa only [Nat.cast_mul,mul_comm (u:ℝ)] using loc.2)
  calc _ = (a n k q)^2 * ((gramFloor k)^2 * _) := by unfold w; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left bound (sq_nonneg (a n k q))
       _ = _ := by ring

#print axioms masked_right_energy
#print axioms masked_left_energy
end
end ClosedCusp.AllEndpoints
