import SmoothPrices.Envelope
namespace K1Next.SmoothPrices
open LegendreP2.Skeleton LegendreP2.Proofs
noncomputable section
set_option maxHeartbeats 0

structure Rates where
  g : ℚ
  d : ℚ
  phase : ℚ
  main : ℚ
  err : ℚ

def Rates.ok (v : Rates) (a b : ℚ) : Prop :=
  0<a ∧ a≤b ∧ 0≤v.g ∧ 0≤v.d ∧ 0<v.g*a+v.d ∧ 0≤v.phase ∧ 0≤v.main ∧ 0≤v.err ∧
  b≤v.main*(v.g*b+v.d) ∧ b*v.phase≤v.err*(v.g*a+v.d)^2
instance (v : Rates) (a b : ℚ) : Decidable (v.ok a b) := by unfold Rates.ok;infer_instance

theorem Rates.fund (v : Rates) {a b : ℚ} (ok : v.ok a b) (x G : ℝ)
    (low : (a:ℝ)≤x) (high : x≤(b:ℝ)) (gram : (v.g:ℝ)*x+v.d≤G) :
    x*(1/G+(v.phase:ℝ)/G^2)≤((v.main+v.err:ℚ):ℝ) := by
  obtain ⟨a0,ab,c0,d0,p0,k0,m0,e0,main,err⟩ := ok
  have c := (Rat.cast_nonneg (K:=ℝ)).mpr c0
  have d := (Rat.cast_nonneg (K:=ℝ)).mpr d0
  have x0 := ((Rat.cast_pos (K:=ℝ)).mpr a0).trans_le low
  have D : 0<(v.g:ℝ)*a+v.d := by exact_mod_cast p0
  have L : (v.g:ℝ)*a+v.d ≤ v.g*x+v.d := add_le_add (mul_le_mul_of_nonneg_left low c) le_rfl
  have H : (v.g:ℝ)*x+v.d ≤ v.g*b+v.d := add_le_add (mul_le_mul_of_nonneg_left high c) le_rfl
  have Dx := D.trans_le L
  have Gb := Dx.trans_le H
  have Gp := Dx.trans_le gram
  have phase := (Rat.cast_nonneg (K:=ℝ)).mpr k0
  have m := (Rat.cast_nonneg (K:=ℝ)).mpr m0
  have e := (Rat.cast_nonneg (K:=ℝ)).mpr e0
  have main' : (b:ℝ) ≤ v.main*((v.g:ℝ)*b+v.d) := by exact_mod_cast main
  have err' : (b:ℝ)*v.phase ≤ v.err*((v.g:ℝ)*a+v.d)^2 := by exact_mod_cast err
  have increasing : x/((v.g:ℝ)*x+v.d)≤b/((v.g:ℝ)*b+v.d) := by
    rw [div_le_div_iff₀ Dx Gb]
    nlinarith only [mul_le_mul_of_nonneg_right high d]
  have mainbound := (div_le_div_of_nonneg_left x0.le Dx gram).trans (increasing.trans ((div_le_iff₀ Gb).mpr main'))
  have errbound : x*(v.phase:ℝ)/G^2≤v.err :=
    (div_le_iff₀ (sq_pos_of_pos Gp)).mpr ((mul_le_mul_of_nonneg_right high phase).trans (err'.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ D.le (L.trans gram) 2) e)))
  rw [Rat.cast_add]
  convert add_le_add mainbound errbound using 1 <;> ring
#print axioms Rates.fund
end
end K1Next.SmoothPrices
