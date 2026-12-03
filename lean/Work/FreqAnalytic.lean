import FreqTiles
import LegendreP2.Proofs.H28.FreqRayMoments
namespace K1Next.Wide.Tiles
open LegendreP2.Interval LegendreP2.Proofs.H28 LegendreP2.Proofs.G28 Finset Real
noncomputable section

def analyticMoments (t : Tile) (l f : ℚ) : Bool :=
  let p : ℚ := 314159/100000
  decide (1≤t.price.order ∧ 0≤l ∧ 0≤f ∧ (t.price.order:ℚ)≤(expPoint 32 l).lo ∧
    (t.price.order:ℚ)≤f^4 ∧ 1/2+(1+l)/p≤t.data.flat ∧
    1/2+3/p≤t.data.inverse ∧ (1/2+4/p)*f≤t.data.fourth)

theorem analyticSound (t : Tile) (l f : ℚ) (h : analyticMoments t l f=true) :
    ∀ p, ∑ k∈Icc 1 t.price.order, gridTerm p t.price.order k ≤ (t.data.moment p:ℝ) := by
  obtain ⟨hk,lp,fp,lk,fk,flat,inv,qr⟩ := of_decide_eq_true h
  have pp : (314159/100000:ℝ)≤Real.pi := (by interval_cert 34 16 : (314159/100000:ℝ)<Real.pi).le
  have kl : (t.price.order:ℝ)≤(expPoint 32 l).lo := by exact_mod_cast lk
  have kp : 0<(t.price.order:ℝ) := by exact_mod_cast hk
  have logK : log t.price.order ≤ (l:ℝ) := (log_le_iff_le_exp kp).mpr (kl.trans (expPoint_sound 32 l).1)
  have kf : (t.price.order:ℝ)≤(f:ℝ)^4 := by exact_mod_cast fk
  have fn : 0≤(f:ℝ) := Rat.cast_nonneg.mpr fp
  have fr : (t.price.order:ℝ)^(1/4:ℝ) ≤ (f:ℝ) := by
    have r := rpow_le_rpow kp.le kf (by norm_num : (0:ℝ)≤1/4)
    rw [← rpow_natCast (f:ℝ) 4, ← rpow_mul fn] at r
    norm_num at r
    exact r
  have lg : 0≤log (t.price.order:ℝ) := log_nonneg (by exact_mod_cast hk)
  intro p
  cases p with
  | flat =>
    apply (rayFlatMoment t.price.order).trans
    calc 1/2+(1+log t.price.order)/Real.pi ≤ 1/2+(1+(l:ℝ))/(314159/100000) := by
           exact add_le_add_right (div_le_div₀ (by linarith) (add_le_add_right logK _) (by norm_num) pp) _
         _ ≤ _ := by change _≤(t.data.flat:ℝ);simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr flat
  | invRoot =>
    apply (rayInverseMoment t.price.order hk).trans
    calc 1/2+3/Real.pi ≤ 1/2+3/(314159/100000:ℝ) := by gcongr
         _ ≤ _ := by change _≤(t.data.inverse:ℝ);simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr inv
  | fourthRoot =>
    apply (rayFourthMoment t.price.order hk).trans
    calc (1/2+4/Real.pi)*(t.price.order:ℝ)^(1/4:ℝ) ≤ (1/2+4/(314159/100000:ℝ))*(f:ℝ) := by gcongr
         _ ≤ _ := by change _≤(t.data.fourth:ℝ);simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr qr
#print axioms analyticSound
end
end K1Next.Wide.Tiles
