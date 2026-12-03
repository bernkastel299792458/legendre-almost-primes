import ModMass
import WideOddSignal
namespace K1Next.Wide.Physical
open LegendreP2.Skeleton LegendreP2.Proofs G28 PrimeAlternative Finset Real
noncomputable section
set_option maxHeartbeats 3000000

theorem commonPhase {ι : Type} (s : HardSignal ι) (w : ι → ℝ) (x shift : ℝ) (k : ℕ) :
    shiftedTransform s w x shift k = fourierE (k*shift)*s.transform w x k := by
  unfold shiftedTransform HardSignal.transform
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have e : fourierE (k*(x/s.modulus i+shift))=fourierE (k*shift)*fourierE (k*(x/s.modulus i)) := by
    unfold fourierE
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e];ring

theorem shifted_eq {ι : Type} (s : HardSignal ι) (x h shift : ℝ) (K : ℕ) :
    shiftedAC s x h shift K = s.ac x h K := by
  unfold shiftedAC HardSignal.ac
  apply sum_congr rfl
  intro k _
  simp only [commonPhase,←mul_sub,norm_mul,
    show ‖fourierE ((k:ℝ)*shift)‖=1 from Complex.norm_exp_ofReal_mul_I _,one_mul]

theorem oddLowMass (r : BandRow) (b : OuterBlock) (n : ℕ) (lev cut : ℚ) (Y : ℝ)
    (yn : 0≤Y) (wgt : ∀ q∈blockPrimes r n b, |(r.kernel n).W-(r.kernel n).w q|≤1) :
    PhysicalAC.mass (PhysicalAC.low (oddSignal r n b lev cut) Y) ≤
      (Y/2)*(∑ q∈blockPrimes r n b, (q:ℝ)⁻¹) := by
  let D := oddModuli (r.cut n cut)
  let Q := blockPrimes r n b
  unfold PhysicalAC.mass PhysicalAC.low PhysicalAC.part oddSignal
  simp only [sum_filter,sum_product]
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  have qp : 0<(q:ℝ) := by exact_mod_cast (Nat.mem_primesBelow.mp (mem_filter.mp hq).1).2.pos
  let S := D.filter (fun d : ℕ=>2*(q:ℝ)*d≤Y)
  have sub : S⊆Icc 1 ⌊Y/(2*q)⌋₊ := by
    intro d hd
    obtain ⟨box,cutoff⟩ := mem_filter.mp hd
    have pos : 0<d := by obtain ⟨k,he⟩:=oddModuli_odd box;omega
    exact mem_Icc.mpr ⟨pos,Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (by linarith only [cutoff]))⟩
  have cb : (S.card:ℝ) ≤ Y/(2*q) := by
    have natb := card_le_card sub
    simp only [Nat.card_Icc,add_tsub_cancel_right] at natb
    exact (show (S.card:ℝ)≤⌊Y/(2*q)⌋₊ by exact_mod_cast natb).trans (Nat.floor_le (by positivity))
  rw [←sum_filter]
  calc _ ≤ ∑ _d∈S, (1:ℝ) := by
                apply sum_le_sum
                intro d _
                rw [abs_mul]
                exact mul_le_one₀ (wgt q hq) (abs_nonneg _) (oddMeanCoeff_abs_le ..)
       _ = (S.card:ℝ) := by simp
       _ ≤ _ := cb.trans_eq (by ring)

#print axioms shifted_eq
#print axioms oddLowMass
end
end K1Next.Wide.Physical
