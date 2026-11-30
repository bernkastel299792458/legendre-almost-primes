import LegendreP2.Proofs.G28.OddLayerRates

/-! S7-00, V6 odd-tree tariffs. The five short-ratio front-table queries
share the single endpoint value at 3. The three empty inner bands have
zero pair charge for every real window. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton Finset
noncomputable section

theorem upper_layer_short (K s : ℝ) (hs : s < 3) (N : ℕ) :
    layerSum .upper K s (N+1) = (3*K/s)*(1+layerSum .upper K 3 (N+1))-1 := by
  have step (j : ℕ) : (if (j+2)%2 = 1 then lossLayer K (j+2) s else 0) =
      (3*K/s)*(if (j+2)%2 = 1 then lossLayer K (j+2) 3 else 0) := by
    by_cases hj : (j+2)%2 = 1
    · have odd : Odd (j+2) := Nat.odd_iff.mpr hj
      simp only [hj,ite_true,lossLayer,odd,hs,lt_irrefl,and_true,and_false,ite_false]
    · simp only [ite_eq_right hj,mul_zero]
  induction N with
  | zero => simp [layerSum,lossLayer,hs,Finset.sum_range_succ]
  | succ N ih =>
    have next (t : ℝ) : layerSum .upper K t (N+2) =
        layerSum .upper K t (N+1) + (if (N+2)%2=1 then lossLayer K (N+2) t else 0) := by
      unfold layerSum; rw [Finset.sum_range_succ]; rfl
    rw [next s,next 3,ih,step N]
    ring

def TightOddLongSamples : Prop :=
  ∀ (i : Fin tightPlan.jobs.length) (lev cut L : ℚ),
    tightPlan.jobs[i].model = .oddTree lev cut 463181 →
    tightOddLayer180 i = some L → 3 ≤ lev/cut → OddFrontSample lev cut L

def TightOddPositivePairs : Prop :=
  ∀ (i : Fin tightPlan.jobs.length) (lev cut J P : ℚ),
    tightPlan.jobs[i].model = .oddTree lev cut 463181 →
    tightOddRates i = some (J,P) → 0 < P →
    OddPairRate tightRow tightPlan.jobs[i] lev cut P

private def actual (i : ℕ) (j : BlockJob) : Bool :=
  match j.model with
  | .oddTree lev cut _ =>
    match tightOddRates i, tightOddLayer180 i with
    | some (_,P), some L =>
      decide ((0 < P ∨ (P=0 ∧ 119 ≤ i ∧ i ≤ 121)) ∧
        (lev/cut < 3 → 0 < lev/cut ∧
          (3*(100027/100000)/(lev/cut))*(1+tightOddLayerThree)-1 ≤ L))
    | _, _ => false
  | _ => true

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem actual_check : ∀ i : Fin tightPlan.jobs.length, actual i tightPlan.jobs[i] = true := by
  decide +kernel

theorem tightOddTariffs (h : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (n1 : type_of% expLowerSum_sound) (norm : OddNorm64)
    (valid : OnRow tightRow fun n => (tightRow.kernel n).Valid)
    (long : TightOddLongSamples) (three : OddFrontSample 3 1 tightOddLayerThree)
    (pairs : TightOddPositivePairs) (i : Fin tightPlan.jobs.length)
    (lev cut : ℚ) (model : tightPlan.jobs[i].model = .oddTree lev cut 463181)
    (s : AbelStep) (hs : s ∈ tightPlan.jobs[i].block.steps) :
    OddTariff tightRow s lev cut := by
  have ck := actual_check i
  unfold actual at ck
  rw [model] at ck
  cases hr : tightOddRates i with
  | none => simp [hr] at ck
  | some v =>
    obtain ⟨J,P⟩ := v
    cases hL : tightOddLayer180 i with
    | none => simp [hr,hL] at ck
    | some L =>
      simp only [hr,hL,decide_eq_true_eq] at ck
      apply tightOddTariff_of_rates i lev cut J P model hr s hs valid
      · apply tightOddMain_of_frontSample h rs n1 norm i lev cut L J P model hL hr
        by_cases short : lev/cut < 3
        · obtain ⟨hp, price⟩ := ck.2 short
          have hs' : ((lev/cut:ℚ):ℝ)<3 := by exact_mod_cast short
          have hp' : (0:ℝ)<((lev/cut:ℚ):ℝ) := by exact_mod_cast hp
          have at3 : layerSum .upper (100027/100000) 3 64 ≤ (tightOddLayerThree:ℝ) := by
            simpa [OddFrontSample] using three
          have bound := (Rat.cast_le (K := ℝ)).mpr price
          push_cast only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_add,
            Rat.cast_one, Rat.cast_ofNat] at bound
          unfold OddFrontSample
          rw [show (64:ℕ) = 63+1 by decide, upper_layer_short _ _ hs' 63]
          have H := mul_le_mul_of_nonneg_left (add_le_add_left at3 1)
            (by positivity : 0 ≤ 3*(100027/100000)/((lev/cut:ℚ):ℝ))
          push_cast at H ⊢
          linarith only [H,bound]
        · exact long i lev cut L model hL (le_of_not_gt short)
      · rcases ck.1 with pos | ⟨hz,hlo,hhi⟩
        · exact pairs i lev cut J P model hr pos
        · subst P
          exact tightOddZeroPairRate i ⟨hlo,hhi⟩ lev cut model valid

#print axioms tightOddTariffs
end
end LegendreP2.Proofs.G28
