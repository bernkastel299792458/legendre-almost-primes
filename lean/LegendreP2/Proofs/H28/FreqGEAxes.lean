import LegendreP2.Proofs.H28.ProductEnergy
import LegendreP2.Proofs.G28.OddDyadic

/-! S7 F-SQ, JOINT_PROOF §IV. The two upper endpoints of the dyadic
g,e grid are QR/(ge) and R/(ge). An outer bin of index j implies
R ≤ geu·2^(j+1) for every actual representation m=qu. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 Finset
noncomputable section

theorem geFiberBounds (S : Finset ℕ) (T : ℝ) (j : ℕ)
    (axis : ∀ n ∈ S, 0 < n ∧ (n:ℝ) ≤ T) (n : ℕ)
    (hn : n ∈ boxFiber S (oddBin T) j) :
    oddBoxTop T j/2 < (n:ℝ) ∧ (n:ℝ) ≤ oddBoxTop T j := by
  obtain ⟨member,eq⟩ := mem_filter.mp hn
  obtain ⟨pos,up⟩ := axis n member
  simpa only [← eq] using oddBin_mem T n pos up

theorem geFiberFull (S : Finset ℕ) (T : ℝ) (j : ℕ)
    (axis : ∀ n ∈ S, 0 < n ∧ (n:ℝ) ≤ T) :
    boxFiber S (oddBin T) j ⊆ fullAxis (oddBoxTop T j/2) (oddBoxTop T j) := by
  intro n hn
  have loc := geFiberBounds S T j axis n hn
  have pos := (axis n (mem_filter.mp hn).1).1
  exact mem_Ioc.mpr ⟨(Nat.floor_lt' pos.ne').mpr loc.1,Nat.le_floor loc.2⟩

theorem gePhysicalAxes (Q S : Finset ℕ) (M g e : ℕ) (T R : ℝ)
    (hg : 0 < g) (he : 0 < e) (qbound : ∀ q ∈ Q, 0 < q ∧ (q:ℝ) ≤ T)
    (sbound : ∀ n ∈ S, (n:ℝ) ≤ R) :
    (∀ u ∈ geAxis S M g e, 0 < u ∧ (u:ℝ) ≤ R/(g*e:ℕ)) ∧
    (∀ m ∈ productAxis Q (geAxis S M g e), 0 < m ∧ (m:ℝ) ≤ T*R/(g*e:ℕ)) := by
  have k0 : (0:ℝ) < (g*e:ℕ) := by exact_mod_cast Nat.mul_pos hg he
  have inner (u : ℕ) (hu : u ∈ geAxis S M g e) :
      0 < u ∧ (u:ℝ) ≤ R/(g*e:ℕ) := by
    obtain ⟨range,mem⟩ := mem_filter.mp hu
    refine ⟨(mem_Icc.mp range).1,(le_div_iff₀ k0).mpr ?_⟩
    simpa only [Nat.cast_mul,mul_comm (u:ℝ)] using sbound _ mem
  refine ⟨inner,?_⟩
  intro m hm
  obtain ⟨⟨q,u⟩,hqu,rfl⟩ := mem_image.mp hm
  obtain ⟨hq,hu⟩ := mem_product.mp hqu
  have aq := qbound q hq
  have au := inner u hu
  refine ⟨Nat.mul_pos aq.1 au.1,?_⟩
  have t0 := (Nat.cast_nonneg (α:=ℝ) q).trans aq.2
  simpa only [Nat.cast_mul,mul_div_assoc] using mul_le_mul aq.2 au.2 (Nat.cast_nonneg u) t0

theorem geOuterCut {T R : ℝ} {g e q u j : ℕ} (hg : 0 < g) (he : 0 < e)
    (tpos : 0 < T) (qUpper : (q:ℝ) ≤ T)
    (lower : oddBoxTop (T*R/(g*e:ℕ)) j/2 < ((q*u:ℕ):ℝ)) :
    R ≤ ((g*e*u:ℕ):ℝ)*(2:ℝ)^(j+1) := by
  have k0 : (0:ℝ) < (g*e:ℕ) := by exact_mod_cast Nat.mul_pos hg he
  change T*R/(g*e:ℕ)/2^j/2 < _ at lower
  rw [div_lt_iff₀ (by norm_num),div_lt_iff₀ (by positivity),div_lt_iff₀ k0] at lower
  apply (mul_le_mul_iff_right₀ tpos).mp
  simp only [Nat.cast_mul,pow_succ] at *
  calc
    T*R ≤ ((q*u*2)*2^j)*(g*e:ℝ) := lower.le
    _ = q*((g*e*u)*(2^j*2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right qUpper (by positivity)

theorem geProductMean (Q J : Finset ℕ) (w b : ℕ → ℝ) (T U α β : ℝ) (j : ℕ)
    (up : 0 ≤ U) (inj : Set.InjOn (fun t : ℕ × ℕ => t.1*t.2) (Q ×ˢ J : Finset (ℕ × ℕ)))
    (qpos : ∀ q ∈ Q, 0 < q) (amplitude : ∀ q ∈ Q, w q ^ 2 ≤ α^2)
    (inner : ∀ q ∈ Q, (∑ u ∈ J.filter (fun u => oddBin T (q*u)=j), b u^2) ≤
      β^2*U/(q:ℝ)) :
    (∑ m ∈ boxFiber (productAxis Q J) (oddBin T) j, |productWeight Q J w b m|^2) ≤
      α^2*β^2*(∑ q ∈ Q, (q:ℝ)⁻¹)*U := by
  simp only [sq_abs,boxFiber,productEnergy Q J w b inj]
  calc
    _ ≤ ∑ q ∈ Q, α^2*(β^2*U/q) := by
      apply sum_le_sum
      intro q hq
      exact mul_le_mul (amplitude q hq) (inner q hq) (sum_nonneg (fun _ _ => sq_nonneg _))
        (sq_nonneg _)
    _ = _ := by
      simp only [div_eq_mul_inv,mul_assoc,← mul_sum]
      ring

#print axioms gePhysicalAxes
#print axioms geOuterCut
#print axioms geProductMean
end
end LegendreP2.Proofs.H28
