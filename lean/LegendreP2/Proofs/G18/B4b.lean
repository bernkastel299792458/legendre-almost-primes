import LegendreP2.Proofs.G18.B4bMoment
import LegendreP2.Proofs.G18.B4bPairs
import LegendreP2.Proofs.G18.OddHarmonic
import LegendreP2.Proofs.G18.B4bAlgebra

/-! Odd-axis bilinear bound from S2/PRIME.md P1, with the right-closed
dyadic boxes of the skeleton. The reciprocals on the second axis lie in
[1/V,2/V], so every positive-frequency contribution admits the same bound. -/
namespace LegendreP2.Proofs.G18
open LegendreP2.Skeleton

private lemma axis_interval {V : ℝ} {v : ℕ} (hV : 2 ≤ V) (hv : v ∈ oddAxis V) :
    V/2 < (v : ℝ) ∧ (v : ℝ) ≤ V := by
  have hm := Finset.mem_Ioc.mp (Finset.mem_filter.mp hv).1
  exact ⟨(Nat.floor_lt (by linarith : 0 ≤ V/2)).mp hm.1,
    (Nat.le_floor_iff (by linarith : 0 ≤ V)).mp hm.2⟩

private lemma offdiag {U V Y : ℝ} {v w : ℕ} (hU : 2 ≤ U) (hV : 2 ≤ V) (hY : 0 < Y)
    (hv : v ∈ oddAxis V) (hw : w ∈ oddAxis V) (hne : w ≠ v)
    (hp : oddPoisson) (hs : oddStationary) :
    ‖∑ u ∈ oddAxis U, fourierE (-(Y*|(v:ℝ)⁻¹-(w:ℝ)⁻¹|)/u)‖ ≤
      (4 + 3/Real.pi*Real.log (2 + 12*Y/(U^2*V))) +
      (U^2*V^2/(2*Real.pi*Y))*(1 / |(v:ℝ)-(w:ℝ)|) +
      16*Real.sqrt (2/Real.pi)*Real.sqrt (Y/(U*V)) := by
  obtain ⟨hvlo,hvhi⟩ := axis_interval hV hv
  obtain ⟨hwlo,hwhi⟩ := axis_interval hV hw
  have hUpos : 0 < U := by linarith
  have hVpos : 0 < V := by linarith
  have hvr : 0 < (v : ℝ) := by linarith
  have hwr : 0 < (w : ℝ) := by linarith
  have hdiff : 0 < |(v:ℝ)-(w:ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne.symm))
  let G := Y*|(v:ℝ)⁻¹-(w:ℝ)⁻¹|
  have heq : G = Y*|(v:ℝ)-(w:ℝ)|/((v:ℝ)*w) := by
    dsimp only [G]
    rw [inv_sub_inv hvr.ne' hwr.ne', abs_div, abs_of_pos (mul_pos hvr hwr), abs_sub_comm]
    ring
  have hG : 0 < G := by rw [heq]; positivity
  have recip {z : ℝ} (hz : V/2 < z) (hz' : z ≤ V) : 1/V ≤ z⁻¹ ∧ z⁻¹ ≤ 2/V := by
    have hzpos : 0 < z := by linarith
    constructor
    · simpa [one_div] using inv_anti₀ hzpos hz'
    · rw [← one_div]
      exact (div_le_div_iff₀ hzpos hVpos).mpr (by linarith)
  have rv := recip hvlo hvhi
  have rw' := recip hwlo hwhi
  have hGcap : G ≤ Y/V := by
    have hh : |(v:ℝ)⁻¹-(w:ℝ)⁻¹| ≤ 1/V := by
      rw [abs_le]
      constructor <;> linarith [rv.1, rv.2, rw'.1, rw'.2, show 2/V = 2*(1/V) by ring]
    calc
      _ ≤ Y*(1/V) := mul_le_mul_of_nonneg_left hh hY.le
      _ = _ := by ring
  have hlog : 2+6*G/U^2 ≤ 2+12*Y/(U^2*V) := by
    calc
      _ ≤ 2+6*(Y/V)/U^2 := by gcongr
      _ ≤ _ := by
        field_simp
        nlinarith
  have hP : 4+3/Real.pi*Real.log (2+6*G/U^2) ≤
      4+3/Real.pi*Real.log (2+12*Y/(U^2*V)) := by
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) hlog) (by positivity))
  have hprod : (v:ℝ)*w ≤ V^2 := by simpa [sq] using mul_le_mul hvhi hwhi hwr.le hVpos.le
  have hzero : U^2/(2*Real.pi*G) ≤ (U^2*V^2/(2*Real.pi*Y))*(1/|(v:ℝ)-w|) := calc
    _ = (U^2*((v:ℝ)*w)/(2*Real.pi*Y))*(1/|(v:ℝ)-w|) := by
      rw [heq]
      field_simp
    _ ≤ _ := by gcongr
  have hosc : Real.sqrt (G/U) ≤ Real.sqrt (Y/(U*V)) := by
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ (Y/V)/U := by gcongr
      _ = _ := by ring
  exact (oddAxis_fourier_bound hp hs U G hU hG).trans <|
    add_le_add (add_le_add hP hzero) (mul_le_mul_of_nonneg_left hosc (by positivity))

/-- B4b. Cauchy on the first axis, followed by the Poisson and stationary
bounds on unequal ordered pairs and a harmonic sum on the second odd axis. -/
theorem oddSingle_bound (hp : oddPoisson) (hs : oddStationary) : oddSingle := by
  classical
  intro U V Y a b η L I J A B hU hV hY ha hb hη hI hJ hIcard hJcard hOdd hL hA hB
  let P := 4 + 3/Real.pi*Real.log (2 + 12*Y/(U^2*V))
  let Z := U^2*V^2/(2*Real.pi*Y)
  let F := 16*Real.sqrt (2/Real.pi)*Real.sqrt (Y/(U*V))
  let n : ℝ := J.card
  let m : ℝ := (oddAxis U).card
  let cost (v w : ℕ) := ‖∑ u ∈ oddAxis U, fourierE (-(Y*|(v:ℝ)⁻¹-(w:ℝ)⁻¹|)/u)‖
  have hUp : 0 < U := by linarith
  have hVp : 0 < V := by linarith
  have hLp : 0 ≤ L := by linarith [Real.log_nonneg (show 1 ≤ V by linarith)]
  have hP : 0 ≤ P := by
    have hh : 0 ≤ 12*Y/(U^2*V) := by positivity
    have hl := Real.log_nonneg (show 1 ≤ 2+12*Y/(U^2*V) by linarith)
    dsimp [P]
    positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hpair (v) (hv : v ∈ J) (w) (hw : w ∈ J) :
      cost v w ≤ (if w = v then m else 0) + P + Z*(1/|(v:ℝ)-w|) + F := by
    by_cases he : w = v
    · subst w
      have hdiag : cost v v = m := by
        simp [cost, m, fourierE]
      simp [hdiag]
      linarith
    · have h := offdiag hU hV hY (hJ hv) (hJ hw) he hp hs
      change cost v w ≤ P + Z*(1/|(v:ℝ)-w|) + F at h
      simpa [he] using h
  have hrow (v) (hv : v ∈ J) : (∑ w ∈ J, cost v w) ≤ m+n*P+Z*L+n*F := by
    calc
      _ ≤ ∑ w ∈ J, ((if w = v then m else 0) + P + Z*(1/|(v:ℝ)-w|) + F) :=
        Finset.sum_le_sum (hpair v hv)
      _ = m+n*P+Z*(∑ w ∈ J, 1/|(v:ℝ)-w|)+n*F := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, hv, n, nsmul_eq_mul]
      _ ≤ _ := by
        have hh := (oddRowHarmonic hV hJ hv).trans hL
        gcongr
  have htotal : (∑ v ∈ J, ∑ w ∈ J, cost v w) ≤
      (b*V)*(η*U) + (b*V)^2*P + (b*V)*Z*L + (b*V)^2*F := by
    calc
      _ ≤ ∑ _v ∈ J, (m+n*P+Z*L+n*F) := Finset.sum_le_sum hrow
      _ = n*m+n^2*P+n*Z*L+n^2*F := by simp [n, nsmul_eq_mul]; ring
      _ ≤ _ := by gcongr
  apply oddSingle_four_roots (norm_nonneg _) ha hη hb hUp hVp hY hLp hP
  exact (oddSingle_sq_le I J U Y A B hI hA hB).trans
    (mul_le_mul hIcard htotal (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => norm_nonneg _) (mul_nonneg ha hUp.le))

#print axioms oddSingle_bound

end LegendreP2.Proofs.G18
