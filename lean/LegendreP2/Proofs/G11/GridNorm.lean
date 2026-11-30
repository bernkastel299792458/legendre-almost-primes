import LegendreP2.Proofs.G11.GridCertificate

/-! R4, R1 audit_rosser_envelope and S9 §3. A left endpoint bound on each
unit interval and the support endpoint 66 give the norm hypothesis of R4.
The last numerical comparison uses natural numbers and the proved upper
bound 2.7182818286 for exp(1). -/

noncomputable section
open Real LegendreP2.Skeleton
namespace LegendreP2.Proofs.G11

/-- The cell indexed by `i` is [i+2,i+3). Numerators have denominator 2^180. -/
def UnitBounds64 (K : ℝ) (A : Fin 64 → ℕ) : Prop :=
  ∀ (i : Fin 64) (u : ℝ), ((i.val+2 : ℕ) : ℝ) ≤ u → u < ((i.val+3 : ℕ) : ℝ) →
    lossLayer K 64 u ≤ (A i : ℝ)/2^180

/-- Pass from the certified grid of width 1/2048 to the integer endpoints.
The last premise contains only comparisons between finite table entries. -/
theorem unitBounds64_of_grid {K : ℝ} {H : ℕ → ℕ → ℝ} (A : Fin 64 → ℕ)
    (hK : 1 ≤ K) (C : RosserGridChecks ℝ 2048 64 K H)
    (hrow : ∀ (i : Fin 64) (j : ℕ), (i.val+2)*2048 ≤ j → j < (i.val+3)*2048 →
      H 64 j ≤ (A i : ℝ)/2^180) : UnitBounds64 K A := by
  intro i u hlo hhi
  have hu : 0 ≤ u * 2048 := by
    have h := (Nat.cast_nonneg (α := ℝ) (i.val+2)).trans hlo
    positivity
  let j := ⌊u*2048⌋₊
  have hl : (i.val+2)*2048 ≤ j := Nat.le_floor (by
    push_cast
    push_cast at hlo
    linarith)
  have hr : j < (i.val+3)*2048 := (Nat.floor_lt hu).mpr (by
    push_cast
    push_cast at hhi
    linarith)
  have hmin : 2*2048 ≤ j :=
    (Nat.mul_le_mul_right 2048 (Nat.le_add_left 2 i.val)).trans hl
  have hx : gridPoint 2048 j ≤ u := (div_le_iff₀ (by norm_num)).mpr (Nat.floor_le hu)
  have hx' : u < gridPoint 2048 (j+1) := by
    change u < ((j+1 : ℕ) : ℝ)/2048
    rw [Nat.cast_add_one]
    exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2048)).mpr (Nat.lt_floor_add_one (u*2048))
  apply (rosserGrid_sound (by decide) hK C 64 (by decide) (by decide) j
    (by simpa [Nat.odd_iff] using hmin) u hx hx').trans
  exact hrow i j hl hr

abbrev normCheck (a n m : ℕ) : Prop :=
  a * m * 27182818286^m * 10^15 ≤ 3 * 2^180 * n * 10000000000^m

private theorem node_norm (a n m : ℕ) (hm : 0 < m) (hc : normCheck a n m) :
    (a : ℝ) / 2^180 ≤ ((n : ℝ) / 10^15) * (3 * exp (-(m : ℝ)) / m) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have he : exp (m : ℝ) ≤ (27182818286 / 10000000000 : ℝ)^m := by
    calc
      exp (m : ℝ) = exp ((m : ℝ) * 1) := by rw [mul_one]
      _ = (exp 1)^m := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le
        (by convert Real.exp_one_lt_d9.le using 1 <;> norm_num) _
  have hr : (a : ℝ) * m * (27182818286 / 10000000000 : ℝ)^m * 10^15 ≤
      3 * 2^180 * n := by
    rw [div_pow, show (a : ℝ) * m * (27182818286^m / 10000000000^m) * 10^15 =
      ((a : ℝ) * m * 27182818286^m * 10^15) / 10000000000^m by ring,
      div_le_iff₀ (by positivity)]
    exact_mod_cast hc
  have hb : (a : ℝ) * m * exp m * 10^15 ≤ 3 * 2^180 * n := by
    calc
      _ ≤ (a : ℝ) * m * (27182818286 / 10000000000 : ℝ)^m * 10^15 := by gcongr
      _ ≤ _ := hr
  rw [Real.exp_neg, div_le_iff₀ (by positivity : (0 : ℝ) < 2^180)]
  rw [show ((n : ℝ) / 10^15) * (3 * (exp (m : ℝ))⁻¹ / m) * 2^180 =
      (3 * 2^180 * n) / ((m : ℝ) * exp m * 10^15) by
        simp only [div_eq_mul_inv, mul_inv_rev]; ring]
  apply (le_div_iff₀ (by positivity)).2
  simpa only [mul_assoc] using hb

private theorem cell_majorant (u v : ℝ) (hu : 2 ≤ u) (hv : 3 ≤ v) (huv : u ≤ v) :
    3 * exp (-v) / v ≤ rosserH u := by
  have he := exp_le_exp.mpr (neg_le_neg huv)
  have hv0 : 0 < v := by linarith
  have hshort : 3 * exp (-v) / v ≤ exp (-u) := by
    apply (div_le_iff₀ hv0).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hv) (exp_pos (-u)).le]
  unfold rosserH
  split_ifs with h2 h3
  · simpa only [le_antisymm h2 hu] using hshort
  · exact hshort
  · calc
      _ ≤ 3 * exp (-u) / v := by gcongr
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by linarith) huv

/-- A checked integer inequality at each right endpoint converts the real
left-rectangle bounds into the norm hypothesis in `envelope_tail`. -/
theorem norm64_of_unit_bounds (K : ℝ) (A : Fin 64 → ℕ) (n : ℕ)
    (hc : ∀ i : Fin 64, normCheck (A i) n (i.val+3))
    (hcell : UnitBounds64 K A) :
    ∀ u : ℝ, 2 ≤ u → lossLayer K 64 u ≤ ((n : ℝ)/10^15) * rosserH u := by
  intro u hu
  by_cases h66 : u < 66
  · have hu0 : 0 ≤ u := by linarith
    have hlo : 2 ≤ ⌊u⌋₊ := Nat.le_floor hu
    have hhi : ⌊u⌋₊ < 66 := (Nat.floor_lt hu0).mpr (by exact_mod_cast h66)
    let i : Fin 64 := ⟨⌊u⌋₊-2, by omega⟩
    have hleft : i.val+2 = ⌊u⌋₊ := by dsimp [i]; omega
    have hright : i.val+3 = ⌊u⌋₊+1 := by omega
    have hl : ((i.val+2 : ℕ) : ℝ) ≤ u := by rw [hleft]; exact Nat.floor_le hu0
    have hr : u < ((i.val+3 : ℕ) : ℝ) := by
      rw [hright, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one u
    exact (hcell i u hl hr).trans <| (node_norm (A i) n _ (by omega) (hc i)).trans <|
      mul_le_mul_of_nonneg_left (cell_majorant u _ hu (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i.val]) hr.le)
        (by positivity)
  · rw [lossLayer_cutoff K 64 u (by norm_num; linarith)]
    have h : 0 ≤ rosserH u := by
      unfold rosserH
      split_ifs <;> positivity
    positivity

/-- Numerators at the 64 integer left endpoints for K = 1. -/
def oneSamples64 : Vector ℕ 64 := #v[
  836510978380474102128911530495780413158492072, 260852271949528689860236398496788101398807338, 65426890352582865596212916744727048658818520, 9181545143484635276103386008114228428426404,
  937005505979751067060239095011228878254833, 74051074981046676737057919990606153981277, 4683584119667917907041339967562424321850, 247330935969615570837260615488908588076,
  11146163604470327645189949872946585625, 436156038918960102893586236387576762, 15060377981435026909697753520771382, 463966628465765945118374321530874,
  12880014269300827647265015670281, 324938046764435077745006461419, 7500692897126270140260843592, 159413111926978779827379073,
  3135923954230111752646434, 57364627396006575991154, 979900493024990633793, 15688272211656820553,
  236196846504677694, 3354181447007650, 45049911128672, 573694328675,
  6942788698, 80013523, 879850, 9250,
  95, 3, 2, 2,
  1, 1, 1, 1,
  1, 1, 1, 1,
  1, 1, 1, 1,
  1, 1, 1, 1,
  1, 1, 1, 1,
  1, 1, 1, 1,
  1, 1, 1, 1,
  1, 1, 1, 1]

set_option maxRecDepth 4000 in
private theorem one_norm_check : ∀ i : Fin 64, normCheck (oneSamples64.get i) 12391163 (i.val+3) := by
  decide +kernel

theorem one_norm64 (hcell : UnitBounds64 1 oneSamples64.get) :
    ∀ u : ℝ, 2 ≤ u → lossLayer 1 64 u ≤ (12391163/10^15) * rosserH u :=
  norm64_of_unit_bounds _ _ 12391163 one_norm_check hcell

/-- Numerators at the 64 integer left endpoints for K = (100027/100000). -/
def mixedSamples64 : Vector ℕ 64 := #v[
  912278752087601893088577700161524265966243766, 284576471808545580560556919874481693986631654, 71480453772829668702174767932386414140496706, 10057633857171676783745298056300825342829046,
  1030961556321082368722385438369644183754803, 81950735827232588908060239152079793101643, 5221065369903825348467385640506000555270, 278176708504398264047865056843318427039,
  12666921607522568463533341276976929989, 501629092271678423889722769734250028, 17557833141652344303549679719900784, 549168471568948664992666989880610,
  15503748591389484046461431496401, 398415807190617366286918848495, 9383720110362834892066557447, 203830419289562761987135266,
  4105019993037746698465512, 77009063355959564684931, 1351371853733634611900, 22264569487303395903,
  345554947692774592, 5067498635153801, 70409306865088, 929211372677,
  11674479674, 139930473, 1603175, 17590,
  187, 4, 2, 2,
  1, 1, 1, 1,
  1, 1, 1, 1,
  1, 1, 1, 1,
  1, 1, 1, 1,
  1, 1, 1, 1,
  1, 1, 1, 1,
  1, 1, 1, 1,
  1, 1, 1, 1]

set_option maxRecDepth 4000 in
private theorem mixed_norm_check : ∀ i : Fin 64, normCheck (mixedSamples64.get i) 13518125 (i.val+3) := by
  decide +kernel

theorem mixed_norm64 (hcell : UnitBounds64 (100027/100000) mixedSamples64.get) :
    ∀ u : ℝ, 2 ≤ u → lossLayer (100027/100000) 64 u ≤ (13518125/10^15) * rosserH u :=
  norm64_of_unit_bounds _ _ 13518125 mixed_norm_check hcell

end LegendreP2.Proofs.G11
