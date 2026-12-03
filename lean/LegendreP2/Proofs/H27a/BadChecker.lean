import LegendreP2.Proofs.H27a.BadSplit
import LegendreP2.Proofs.G27.Middle
import LegendreP2.Proofs.H27a.BadInputs
import LegendreP2.Proofs.G21.Band
import LegendreP2.Proofs.G01.N1

/-! S8 bad-square column. A rational acceptance predicate for the two
30-wheel bound on an entire logarithmic row. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton

private theorem exp65 : (10^28:ℝ) ≤ Real.exp 65 := by
  have h : (10^28:ℚ) ≤ G27.badExpLower 65 := by decide +kernel
  exact_mod_cast (Rat.cast_le (K:=ℝ)).mpr h |>.trans (G27.badExpLower_sound 65)

private theorem degree_of_test (r : BandRow) (terms : ℕ) (h : r.DegreeTest terms) :
    r.DegreeOK := by
  obtain ⟨he, hl, ht⟩ := h
  have hE := G01.expLowerSum_sound (r.lo/2) terms (by positivity)
  have hT : (2 : ℝ) < (r.eps : ℝ) * r.lo * (expLowerSum (r.lo/2) terms : ℝ) :=
    by exact_mod_cast ht
  push_cast at hE
  have hP : (0 : ℝ) ≤ (r.eps : ℝ) * r.lo := by positivity
  unfold BandRow.DegreeOK
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_lt_iff₀ (Real.exp_pos _)).mpr (hT.trans_le (mul_le_mul_of_nonneg_left hE hP))

theorem badCheck_sound (r : BandRow) (p : PositiveReceipt) (A H : ℚ)
    (check : BadCheck r p A H) : BadSquareJob r p := by
  obtain ⟨had,hd,hu,hlo,hA,hcut,hs,hH,hfee⟩ := check
  intro n hn hrow
  let k := r.kernel n
  let e := r.tau*r.lo
  let t := r.hi.getD 0
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  have htau := Rat.cast_pos (K:=ℝ) |>.mpr had.2.1
  have he : 0 < (e:ℝ) := Rat.cast_pos.mpr (mul_pos had.2.1 had.1)
  have ha : 0 ≤ (r.a:ℝ) := Rat.cast_nonneg.mpr
    (had.2.2.2.2.2.2.1.trans had.2.2.2.2.2.2.2.1).le
  have hlarge : (10^28:ℝ) ≤ n := by
    have hl : (130:ℝ) ≤ logX n := (by exact_mod_cast hlo : (130:ℝ) ≤ r.lo).trans hrow.1
    have eqn : Real.exp (logX n/2) = n := by
      rw [Real.exp_half, logX, Real.exp_log (sq_pos_of_pos hpos), Real.sqrt_sq hpos.le]
    exact exp65.trans ((Real.exp_le_exp.mpr (by linarith only [hl])).trans_eq eqn)
  have hell : (e:ℝ) ≤ Real.log k.D := by
    change ((r.tau*r.lo:ℚ):ℝ) ≤ Real.log (Real.exp ((r.tau:ℝ)*logX n))
    rw [Rat.cast_mul, Real.log_exp]
    exact mul_le_mul_of_nonneg_left hrow.1 htau.le
  have hcut' : (A:ℝ)+30 ≤ k.z := by
    change (A:ℝ)+30 ≤ Real.exp ((r.tau:ℝ)*logX n) ^ (r.a:ℝ)
    rw [← Real.exp_mul, mul_comm ((r.tau:ℝ)*logX n)]
    have lower := ((Rat.cast_le (K:=ℝ)).mpr hcut).trans (G27.badExpLower_sound _)
    push_cast at lower
    apply lower.trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrow.1 htau.le) ha
  have hA' : (30:ℝ) < A := by exact_mod_cast hA
  have hA0 : 0 < (A:ℝ) := by linarith
  have hv : (e:ℝ)*k.V+1/2 ≤ Real.log A := by
    let q := e*r.V+1/2
    have hq := (Rat.cast_le (K:=ℝ)).mpr hs
    change ((1:ℚ):ℝ) ≤ ((A*G27.badExpLower (-q):ℚ):ℝ) at hq
    rw [Rat.cast_one, Rat.cast_mul] at hq
    have h' := hq.trans (mul_le_mul_of_nonneg_left (G27.badExpLower_sound (-q)) hA0.le)
    rw [Rat.cast_neg, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _),
      one_mul] at h'
    have hq' := (Real.le_log_iff_exp_le hA0).mpr h'
    change (e:ℝ)*(r.V:ℝ)+1/2 ≤ Real.log A
    simpa only [q, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      using hq'
  have hupper := ((Rat.cast_le (K:=ℝ)).mpr hH).trans (G27.badExpLower_sound H)
  have hlog := (Real.log_le_iff_le_exp hA0).mpr hupper
  have hk := (G21.band_geometry r n hn hrow had (degree_of_test r 120 hd)).1
  have hδ : 0 ≤ (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2 := by
    exact ⟨Rat.cast_nonneg.mpr had.2.2.2.1, by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        (Rat.cast_le (K:=ℝ)).mpr had.2.2.2.2.1⟩
  have split := bad_split n r.delta k hk hn hlarge hδ e A he hell hA' hcut' hv
  let C : ℚ := 2*(8/30)^2*(H+1-e*r.V)/(e*A)+1/10^7
  have hC : 0 ≤ (C:ℝ) := by
    dsimp only [C]
    push_cast
    have h : 0 ≤ (H:ℝ)+1-(e:ℝ)*(r.V:ℝ) := by
      change (e:ℝ)*(r.V:ℝ)+1/2 ≤ Real.log A at hv
      linarith
    positivity
  have first : badTotal n r.delta k ≤ (n:ℝ)*(C:ℝ) := by
    apply split.trans (mul_le_mul_of_nonneg_left _ hpos.le)
    dsimp only [C]
    push_cast
    apply add_le_add_left
    apply div_le_div_of_nonneg_right _ (mul_nonneg he.le hA0.le)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    change Real.log A+1-(e:ℝ)*(r.V:ℝ) ≤ (H:ℝ)+1-(e:ℝ)*(r.V:ℝ)
    linarith only [hlog]
  have budget : (C:ℝ)*((r.tau:ℝ)*(t:ℝ)) ≤ 2*(1-(r.delta:ℝ))*(p.bad:ℝ) := by
    change C*(r.tau*t) ≤ 2*(1-r.delta)*p.bad at hfee
    exact_mod_cast hfee
  have ht := hrow.2 t (show t ∈ r.hi from hu)
  have htotal := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht htau.le) hC).trans budget
  apply first.trans
  change _ ≤ ((1-(r.delta:ℝ))*(2*(n:ℝ))/((r.tau:ℝ)*logX n))*(p.bad:ℝ)
  have hlogpos : 0 < (r.tau:ℝ)*logX n := by
    change (e:ℝ) ≤ Real.log (Real.exp ((r.tau:ℝ)*logX n)) at hell
    rw [Real.log_exp] at hell
    exact he.trans_le hell
  rw [div_mul_eq_mul_div, le_div_iff₀ hlogpos, mul_assoc]
  exact (mul_le_mul_of_nonneg_left htotal hpos.le).trans_eq (by ring)

end LegendreP2.Proofs.H27a
