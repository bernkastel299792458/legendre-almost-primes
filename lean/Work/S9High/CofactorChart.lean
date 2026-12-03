import S9High.CofactorFloor
namespace LegendreP2.Proofs.RestrictedCofactor
open LegendreP2.Skeleton LegendreP2.Interval G25 K3 Finset
open private support_sub_full from LegendreP2.Proofs.G28.SquarePrice
set_option maxHeartbeats 0
set_option maxRecDepth 160000

structure Box where
  a : ℚ
  b : ℚ
  d : ℕ
  dLog : ℚ
  mass : ℚ
  deriving Repr

def Box.tier (s : Box) : ℚ := if 23 ≤ s.a then 42/100 else 2
def Box.G (s : Box) : ℚ := s.dLog+GramK3.bonus3 s.d
def Box.credit (s : Box) := s.G*s.mass

def Box.check (s : Box) (R C B : ℕ) (start : ℚ) : Bool := decide
  (start ≤ s.a ∧ 11 ≤ s.a ∧ s.a ≤ s.b ∧ 1 ≤ s.d ∧ s.d ≤ C ∧
   (expPoint 16 s.dLog).hi ≤ (s.d:ℚ) ∧ 0 ≤ s.G ∧
   (s.d:ℚ)*(expPoint 16 s.b).hi*B ≤ (R:ℚ) ∧
   (expPoint 16 (s.mass+s.tier/2/s.a^3+s.tier/2/s.b^3)).hi*s.a ≤ s.b)

def chart (R C B : ℕ) : ℚ → List Box → Bool
  | _, [] => true
  | start, s::ss => s.check R C B start && chart R C B s.b ss

private theorem Box.step (s : Box) {R C B p : ℕ} {cut : ℝ} {start : ℚ}
    (pe : LegendreInputs.PrimeEstimates) (ok : s.check R C B start = true) (p0 : 0<p) (pB : p≤B)
    (lower : (C:ℝ)≤cut) (upper : cut ≤ Real.exp start) :
    gram (gramSupport ((R:ℝ)/p) cut) + (s.credit:ℝ) ≤ gram (gramSupport ((R:ℝ)/p) (Real.exp s.b)) := by
  obtain ⟨sa,eleven,ab,dp,dc,dl,non,fit,hm⟩ := of_decide_eq_true ok
  have ar : (0:ℝ)<s.a := Rat.cast_pos.mpr (by linarith)
  have br : (0:ℝ)<s.b := Rat.cast_pos.mpr (by linarith)
  have er : G28.GramTier (s.a:ℝ) (s.tier:ℝ) := by
    by_cases high : 23 ≤ s.a
    · exact Or.inl ⟨by exact_mod_cast high,by norm_num [Box.tier,high]⟩
    · exact Or.inr ⟨by exact_mod_cast eleven,by norm_num [Box.tier,high]⟩
  have logD := (expPoint_sound 16 s.dLog).2.trans ((Rat.cast_le (K:=ℝ)).mpr dl)
  push_cast at logD
  have logD' : (s.dLog:ℝ) ≤ Real.log s.d := by simpa using Real.log_le_log (Real.exp_pos _) logD
  have gramD : (s.G:ℝ) ≤ gram (gramSupport (s.d:ℝ) s.d) := by
    rw [Box.G,Rat.cast_add]
    exact (add_le_add logD' le_rfl).trans (GramK3.gramBound3 _ dp)
  have cap := (Rat.cast_le (K:=ℝ)).mpr fit
  have cap' := (expPoint_sound 16 s.b).2
  push_cast at cap
  have fits : (s.d:ℝ)*Real.exp s.b ≤ (R:ℝ)/p := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr p0)).mpr
    exact (mul_le_mul (mul_le_mul_of_nonneg_left cap' (Nat.cast_nonneg _)) (Nat.cast_le.mpr pB)
        (Nat.cast_nonneg p) (mul_nonneg (Nat.cast_nonneg _) ((Real.exp_pos _).le.trans cap'))).trans cap
  let x := s.mass+s.tier/2/s.a^3+s.tier/2/s.b^3
  have expBound := mul_le_mul_of_nonneg_right (expPoint_sound 16 x).2 ar.le
  have num := (Rat.cast_le (K:=ℝ)).mpr hm
  push_cast only [Rat.cast_mul] at num
  have value : Real.exp (x:ℝ) ≤ (s.b:ℝ)/s.a := (le_div_iff₀ ar).mpr (expBound.trans num)
  have logBound : (x:ℝ) ≤ Real.log ((s.b:ℝ)/s.a) := by simpa using Real.log_le_log (Real.exp_pos _) value
  rw [Real.log_div br.ne' ar.ne'] at logBound
  have lowerMass : (s.mass:ℝ) ≤ Real.log s.b - Real.log s.a - (s.tier:ℝ)/2/(s.a:ℝ)^3 - (s.tier:ℝ)/2/(s.b:ℝ)^3 := by
    dsimp [x] at logBound
    push_cast at logBound
    linarith
  rw [Box.credit,Rat.cast_mul]
  exact interval_gap pe _ cut s.d s.a s.b s.tier s.G s.mass er (Rat.cast_le.mpr ab)
    (upper.trans (Real.exp_le_exp.mpr (Rat.cast_le.mpr sa))) ((Nat.cast_le.mpr dc).trans lower)
    (Nat.cast_nonneg _) fits (Rat.cast_nonneg.mpr non) gramD lowerMass

theorem chart_sound (pe : LegendreInputs.PrimeEstimates) (ss : List Box) {R C B p : ℕ} {start : ℚ}
    (ok : chart R C B start ss = true) {cut : ℝ} (lower : (C:ℝ) ≤ cut) (upper : cut ≤ Real.exp start)
    (p0 : 0<p) (pB : p ≤ B) :
    gram (gramSupport ((R:ℝ)/p) cut) + ((ss.map Box.credit).sum:ℚ) ≤ gram (gramSupport ((R:ℝ)/p) ((R:ℝ)/p)) := by
  induction ss generalizing cut start with
  | nil =>
    simp only [List.map_nil,List.sum_nil,Rat.cast_zero,add_zero]
    exact Finset.sum_le_sum_of_subset_of_nonneg (support_sub_full _ _) (fun _ _ _ => by positivity)
  | cons s ss ih =>
    simp only [chart,Bool.and_eq_true] at ok
    have hd := s.step pe ok.1 p0 pB lower upper
    obtain ⟨sa,_,ab,_⟩ := of_decide_eq_true ok.1
    have next : (C:ℝ) ≤ Real.exp s.b := lower.trans (upper.trans (Real.exp_le_exp.mpr (Rat.cast_le.mpr (sa.trans ab))))
    have tail := ih ok.2 next (le_refl _)
    simp only [List.map_cons,List.sum_cons,Rat.cast_add]
    linarith only [hd,tail]

#print axioms chart_sound
end LegendreP2.Proofs.RestrictedCofactor
