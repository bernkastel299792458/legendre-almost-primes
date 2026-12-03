import RayOddGrid
import WideOddSignal
import OddFinal
namespace K1Next.Wide.RayOdd
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Interval G28 H28 Finset Real
noncomputable section
set_option maxHeartbeats 1200000

theorem shortMass (t u tau : ℝ) (tt : 4300≤t) (tp : 0<tau) (t1 : tau≤1)
    (gap : u-1/2 ≤ -(1/100)) :
    2*exp (u*t)*64 ≤ (2*exp (t/2)/(tau*t))*(1/10000000) := by
  have tn : 0<t := by linarith
  have et := exp_pos (t/2)
  have pay := G26.tail_power 64 (1/100) 4300 t 1 (by norm_num) (by norm_num) (by norm_num) tt (by norm_num)
  simp only [pow_one] at pay
  have one : 64*t*exp (-(1/100)*t)≤1/10000000 := (pay.trans_lt (by interval_cert 156 16)).le
  have a := exp_le_exp.mpr (mul_le_mul_of_nonneg_right gap tn.le)
  have b := (mul_le_mul_of_nonneg_left a (show 0≤64*t by positivity)).trans one
  rw [sub_mul,show (1/2:ℝ)*t=t/2 by ring, exp_sub] at b
  have b' : 64*t*exp (u*t) ≤ (1/10000000)*exp (t/2) := by
    apply (div_le_iff₀ et).mp; convert b using 1 <;> ring
  have h := mul_le_mul_of_nonneg_right t1 (show 0≤64*t*exp (u*t) by positivity)
  field_simp [ne_of_gt tp,ne_of_gt tn];nlinarith only [b',h]

theorem baseMass (t u s k tau : ℝ) (tt : 4300≤t) (tp : 0<tau) (t1 : tau≤1)
    (gap : u+s-k-1/2 ≤ -(3/500)) :
    (2*exp (u*t))*exp (s*t)/(⌊exp (k*t)⌋₊+1:ℝ) ≤ (2*exp (t/2)/(tau*t))*(1/10000000) := by
  have tn : 0<t := by linarith
  have et := exp_pos (t/2)
  have kt := exp_pos (k*t)
  have ord : exp (k*t)≤(⌊exp (k*t)⌋₊:ℝ)+1 := (Nat.lt_floor_add_one _).le
  apply (div_le_div_of_nonneg_left (by positivity) kt ord).trans
  have pay := G26.tail_power 1 (3/500) 4300 t 1 (by norm_num) (by norm_num) (by norm_num) tt (by norm_num)
  simp only [pow_one,one_mul] at pay
  have one : t*exp (-(3/500)*t)≤1/10000000 := (pay.trans_lt (by interval_cert 156 16)).le
  have a := exp_le_exp.mpr (mul_le_mul_of_nonneg_right gap tn.le)
  have b := (mul_le_mul_of_nonneg_left a tn.le).trans one
  rw [sub_mul,sub_mul,add_mul,show (1/2:ℝ)*t=t/2 by ring,exp_sub,exp_sub,exp_add] at b
  have b' : t*exp (u*t)*exp (s*t) ≤ (1/10000000)*exp (t/2)*exp (k*t) := by
    rw [mul_assoc (1/10000000:ℝ)]
    apply (div_le_iff₀ (mul_pos et kt)).mp; convert b using 1 <;> ring
  have h := mul_le_mul_of_nonneg_right t1 (show 0≤t*exp (u*t)*exp (s*t) by positivity)
  field_simp [kt.ne',tp.ne',tn.ne']
  simp only [mul_comm t k,mul_comm t s] at *
  nlinarith only [b',h]

theorem masses (Q : Finset ℕ) (w : ℕ→ℝ) (t u s k tau z : ℝ) (tt : 4300≤t) (u0 : 0≤u)
    (tp : 0<tau) (t1 : tau≤1) (rs : RosserAPI)
    (pr : ∀ q∈Q, (q:ℝ)<exp (u*t)) (aw : ∀ q∈Q, |w q|≤1)
    (level : 1000≤exp (s*t)) (short : u-1/2 ≤ -(1/100)) (base : u+s-k-1/2 ≤ -(3/500)) :
    let U := (2*exp (t/2)/(tau*t))*(1/10000000)
    (∑ q∈Q, |w q|)*64≤U ∧
    (∑ q∈Q, |w q|)*(∑ d∈oddModuli z, |oddAxisCoeff 463181 z (exp (s*t)) d|)/(⌊exp (k*t)⌋₊+1:ℝ)≤U := by
  intro U
  have tn : 0≤t := by linarith
  have sub : Q⊆range ⌈exp (u*t)⌉₊ := fun q h=>mem_range.mpr (Nat.lt_ceil.mpr (pr q h))
  have count : Q.card≤⌈exp (u*t)⌉₊ := by simpa using card_le_card sub
  have e := one_le_exp (mul_nonneg u0 tn)
  have cap : (Q.card:ℝ)≤2*exp (u*t) := (by exact_mod_cast count : (Q.card:ℝ)≤(⌈exp (u*t)⌉₊:ℝ)).trans (by
    linarith only [Nat.ceil_lt_add_one (Real.exp_nonneg (u*t)),e])
  have price : (∑ q∈Q, |w q|)≤2*exp (u*t) := (sum_le_sum aw).trans (by simpa using cap)
  have inner := oddAxis_mass rs z (exp (s*t)) level
  have lower : (∑ d∈oddModuli z, |oddAxisCoeff 463181 z (exp (s*t)) d|)≤exp (s*t) :=
    inner.trans (by linarith only [exp_pos (s*t)])
  exact ⟨(mul_le_mul_of_nonneg_right price (by norm_num)).trans (shortMass t u tau tt tp t1 short),
    (div_le_div_of_nonneg_right (mul_le_mul price lower (sum_nonneg fun _ _=>abs_nonneg _) (by positivity))
      (by positivity)).trans (baseMass t u s k tau tt tp t1 base)⟩
#print axioms masses
end
end K1Next.Wide.RayOdd
