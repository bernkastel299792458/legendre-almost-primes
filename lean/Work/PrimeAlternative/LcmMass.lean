import LegendreP2.Proofs.G28.Spectrum
import Mathlib.NumberTheory.Harmonic.Bounds

namespace PrimeAlternative.LcmMass
open Finset Real
noncomputable section

private def split (z : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let g := Nat.gcd z.1 z.2
  (g,z.1/g,z.2/g)

private def join (t : ℕ × ℕ × ℕ) : ℕ × ℕ := (t.1*t.2.1,t.1*t.2.2)

private theorem joined (z : ℕ × ℕ) : join (split z) = z := by
  cases z with | mk a b =>
    simp only [join,split, Prod.mk.injEq]
    exact ⟨Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)⟩

private theorem splitMul {a b : ℕ} (ha : 0 < a) :
    (split (a,b)).1*(split (a,b)).2.1*(split (a,b)).2.2 = Nat.lcm a b := by
  let g := Nat.gcd a b
  let i := a/g
  let j := b/g
  have h1 : g*i=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have h2 : g*j=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hp : 0 < g := Nat.gcd_pos_of_pos_left b ha
  change g*i*j = Nat.lcm a b
  apply Nat.eq_of_mul_eq_mul_left hp
  calc g*(g*i*j) = (g*i)*(g*j) := by ring
       _ = a*b := by rw [h1,h2]
       _ = _ := (Nat.gcd_mul_lcm a b).symm

/-- Map each (d,e) into its gcd and its two reduced cofactors before summing.
The three resulting harmonic factors are uniform in the Selberg support. -/
theorem inverse {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N) :
    (∑ t ∈ S ×ˢ S, ((Nat.lcm t.1 t.2:ℕ):ℝ)⁻¹) ≤ (1+log N)^3 := by
  let T := Icc 1 N
  let f : ℕ × ℕ × ℕ → ℝ := fun t => (t.1:ℝ)⁻¹*((t.2.1:ℝ)⁻¹*(t.2.2:ℝ)⁻¹)
  have inj : Set.InjOn split (S ×ˢ S : Finset _) := by
    intro a _ b _ eq
    exact (joined a).symm.trans ((congrArg join eq).trans (joined b))
  have sub : (S ×ˢ S).image split ⊆ T ×ˢ (T ×ˢ T) := by
    intro t ht
    obtain ⟨⟨a,b⟩,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨ha,hb⟩ := mem_product.mp hs
    obtain ⟨ap,an⟩ := mem_Icc.mp (hS ha)
    obtain ⟨bp,bn⟩ := mem_Icc.mp (hS hb)
    have g1 := Nat.gcd_pos_of_pos_left b (by omega : 0<a)
    have ad := Nat.gcd_le_left b (by omega : 0<a)
    have bd := Nat.gcd_le_right a (by omega : 0<b)
    apply mem_product.mpr
    refine ⟨mem_Icc.mpr ⟨g1,ad.trans an⟩,mem_product.mpr ⟨mem_Icc.mpr ⟨?_,(Nat.div_le_self _ _).trans an⟩,
      mem_Icc.mpr ⟨?_,(Nat.div_le_self _ _).trans bn⟩⟩⟩
    · exact Nat.div_pos ad g1
    · exact Nat.div_pos bd g1
  have bill : (∑ t ∈ S ×ˢ S, ((Nat.lcm t.1 t.2:ℕ):ℝ)⁻¹) ≤ ∑ t ∈ T ×ˢ (T ×ˢ T), f t :=
    sum_le_sum_of_injOn split inj sub (by
      rintro ⟨a,b⟩ hp
      have h := (mem_Icc.mp (hS (mem_product.mp hp).1)).1
      rw [← splitMul (b:=b) (by omega : 0<a)]
      simp only [Nat.cast_mul,mul_inv_rev,f]
      ring_nf <;> exact le_rfl) (by intro t _ _; dsimp [f]; positivity)
  have eq : ∑ t ∈ T ×ˢ (T ×ˢ T), f t = (∑ i ∈ T, (i:ℝ)⁻¹)^3 := by
    simp only [f,sum_product,← mul_sum,← sum_mul]
    rw [pow_succ,pow_two]
    ring_nf
  have hm : (∑ i ∈ T,(i:ℝ)⁻¹) ≤ 1+log N := by
    simpa only [T,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log N
  exact bill.trans (eq ▸ pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hm 3)

#print axioms inverse
end
end PrimeAlternative.LcmMass

