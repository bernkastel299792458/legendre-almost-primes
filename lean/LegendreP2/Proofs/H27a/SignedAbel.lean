import LegendreP2.Proofs.H27a.Abel

/-! S8 §3, early marked rows. Charge the appropriate side of each
strict-prefix jump, using the actual range of that knot on the row. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton LegendreP2.Proofs.G27

structure SignedKnots where
  lo : ℚ → ℚ → ℚ
  hi : ℚ → ℚ → ℚ
  bound : ∀ (tlo thi : ℚ), 9/2 ≤ tlo → thi ≤ 11 →
    ∀ (x : ℝ), 0 < x → (tlo:ℝ) ≤ Real.log x → Real.log x ≤ (thi:ℝ) →
    (lo tlo thi:ℝ) ≤ LegendreInputs.Hleft x - LegendreInputs.center x ∧
    LegendreInputs.Hleft x - LegendreInputs.center x ≤ (hi tlo thi:ℝ)

namespace SignedKnots
variable (g : SignedKnots)

def knotPair (x y : ℚ) : ℚ × ℚ :=
  if x ≤ y ∧ y ≤ 11 then
    (max (-knotErr x) (g.lo x y), min (knotErr x) (g.hi x y))
  else (-knotErr x,knotErr x)

def jumpLower (x y w : ℚ) : ℚ :=
  w*(if 0 ≤ w then (g.knotPair x y).1 else (g.knotPair x y).2)

def directedLower (e E a prev : ℚ) : List PrimeCell → ℚ
  | [] => down (g.jumpLower (a*e) (a*E) prev)
  | c :: cs => down (c.height*(2*(c.hi-a)/(c.hi+a)) +
      g.jumpLower (a*e) (a*E) (prev-c.height)) + directedLower e E c.hi c.height cs

private theorem jump_lower {e E a : ℚ} {z : ℝ} (w : ℚ)
    (hb : ((g.knotPair (a*e) (a*E)).1:ℝ) ≤ z ∧ z ≤ ((g.knotPair (a*e) (a*E)).2:ℝ)) :
    (g.jumpLower (a*e) (a*E) w:ℝ) ≤ (w:ℝ)*z := by
  unfold jumpLower
  split_ifs with h
  · simpa only [Rat.cast_mul] using mul_le_mul_of_nonneg_left hb.1 (Rat.cast_nonneg.mpr h)
  · simpa only [Rat.cast_mul] using mul_le_mul_of_nonpos_left hb.2 (Rat.cast_nonpos.mpr (le_of_not_ge h))

theorem directedLower_sound (H : ℚ → ℝ) (M : ℝ) {e E lo : ℚ}
    (herr : ∀ a : ℚ, lo ≤ a →
      ((g.knotPair (a*e) (a*E)).1:ℝ) ≤ H a - Real.log (a:ℝ) - M ∧
      H a - Real.log (a:ℝ) - M ≤ ((g.knotPair (a*e) (a*E)).2:ℝ))
    {a b : ℚ} (prev : ℚ) (cs : List PrimeCell) (hlo : lo ≤ a) (ha : 0 < a) (hf : Fits a b cs = true) :
    (g.directedLower e E a prev cs:ℝ) ≤ prefixSum H a cs + (prev:ℝ)*(H a-Real.log (a:ℝ)-M) := by
  induction cs generalizing a prev with
  | nil =>
    simp only [directedLower,prefixSum,zero_add]
    exact ((Rat.cast_le (K:=ℝ)).mpr (down_le _)).trans (g.jump_lower prev (herr a hlo))
  | cons c cs ih =>
    obtain ⟨⟨hg,hw⟩,hr⟩ : (a < c.hi ∧ 0 ≤ c.height) ∧ Fits c.hi b cs = true := by simpa [Fits] using hf
    have tail := ih c.height (hlo.trans hg.le) (ha.trans hg) hr
    have err := g.jump_lower (prev-c.height) (herr a hlo)
    rw [Rat.cast_sub] at err
    have ll := logLower (Rat.cast_pos.mpr ha) (Rat.cast_lt.mpr hg)
    have area := mul_le_mul_of_nonneg_left ll ((Rat.cast_nonneg (K:=ℝ)).mpr hw)
    have rd := (Rat.cast_le (K:=ℝ)).mpr (down_le (c.height*(2*(c.hi-a)/(c.hi+a)) +
      g.jumpLower (a*e) (a*E) (prev-c.height)))
    simp only [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat] at rd
    simp only [directedLower,prefixSum,Rat.cast_add]
    linarith only [tail,err,area,rd]

theorem markedColumnDirected (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (p : PositiveReceipt)
    (cs : List PrimeCell) (hadm : r.Admissible) (ha : 9/2 ≤ r.a*(r.tau*r.lo))
    (hf : Fits r.a r.b cs = true)
    (hprice : p.marked ≤ g.directedLower (r.tau*r.lo) (r.tau*(r.hi.getD 0)) r.a 0 cs)
    (haxis : OnRow r (fun n => AxisLower r n r.a cs)) : MarkedJob r p := by
  intro n hn hc
  let e := r.tau*r.lo
  let E := r.tau*(r.hi.getD 0)
  let ell := (r.tau:ℝ)*logX n
  let M := Real.log ell + LegendreInputs.mertensConstant
  let H (a : ℚ) := LegendreInputs.Hleft (r.cut n a)
  have er := mul_pos hadm.2.1 hadm.1
  have inc : (e:ℝ) ≤ ell := by
    dsimp [e,ell]; rw [Rat.cast_mul]
    exact mul_le_mul_of_nonneg_left hc.1 (Rat.cast_nonneg.mpr hadm.2.1.le)
  have ellpos := (Rat.cast_pos.mpr er).trans_le inc
  have hapos := hadm.2.2.2.2.2.2.1.trans hadm.2.2.2.2.2.2.2.1
  have herr (a : ℚ) (hl : r.a ≤ a) :
      ((g.knotPair (a*e) (a*E)).1:ℝ) ≤ H a-Real.log (a:ℝ)-M ∧
      H a-Real.log (a:ℝ)-M ≤ ((g.knotPair (a*e) (a*E)).2:ℝ) := by
    have ar := Rat.cast_pos (K:=ℝ) |>.mpr (hapos.trans_le hl)
    have hcut := cut_exp r n a
    have hlog : Real.log (r.cut n a) = (a:ℝ)*ell := by rw [hcut,Real.log_exp]
    have hz : 0 < r.cut n a := hcut ▸ Real.exp_pos _
    have lx : 9/2 ≤ a*e := ha.trans (mul_le_mul_of_nonneg_right hl er.le)
    have ll : ((a*e:ℚ):ℝ) ≤ Real.log (r.cut n a) := by
      rw [hlog,Rat.cast_mul]; exact mul_le_mul_of_nonneg_left inc ar.le
    have base := abs_le.mp (knotErr_sound pe lx hz ll)
    have eqn : H a-Real.log (a:ℝ)-M = LegendreInputs.Hleft (r.cut n a)-LegendreInputs.center (r.cut n a) := by
      rw [LegendreInputs.center,hlog,Real.log_mul ar.ne' ellpos.ne']; dsimp [H,M]; ring
    rw [eqn]; unfold knotPair
    split_ifs with h
    · have leTop : ell ≤ (E:ℝ) := by
        cases hh : r.hi with
        | none =>
          have z : E = 0 := by simp [E,hh]
          have hbad := h.1
          rw [z,mul_zero] at hbad
          linarith
        | some b =>
          have top := hc.2 b (by simp [hh])
          simpa [ell,E,hh] using mul_le_mul_of_nonneg_left top (Rat.cast_nonneg.mpr hadm.2.1.le)
      have sm := g.bound _ _ lx h.2 _ hz ll (by
        rw [hlog,Rat.cast_mul]; exact mul_le_mul_of_nonneg_left leTop ar.le)
      simp only [Rat.cast_max,Rat.cast_min,Rat.cast_neg]
      exact ⟨max_le base.1 sm.1,le_min base.2 sm.2⟩
    · simpa using base
  have val := g.directedLower_sound H M herr 0 cs le_rfl hapos hf
  simp only [Rat.cast_zero,zero_mul,add_zero] at val
  have hmass : 0 ≤ r.unitMass n := by
    change 0 ≤ (1-(r.delta:ℝ))*(2*n)/ell
    have hd : (r.delta:ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K:=ℝ)).mpr hadm.2.2.2.2.1
    exact div_nonneg (mul_nonneg (by linarith) (by positivity)) ellpos.le
  rw [markedAxis_total]
  exact (mul_le_mul_of_nonneg_left (((Rat.cast_le (K:=ℝ)).mpr hprice).trans val) hmass).trans
    (axisLower_sum r n ellpos r.a r.b cs hf (haxis n hn hc))

end SignedKnots
end LegendreP2.Proofs.H27a
