import LegendreP2.Proofs.G23.Rows
import LegendreP2.Interval.Exp

/-! S9 §4. Reusable closed log-window and half-open prime-band checks.
The bucket endpoints are inclusive integers. The upper end is tested
strictly against the lower endpoint enclosure for the moving sieve top. -/

namespace LegendreP2.Proofs.H23
open LegendreP2.Skeleton LegendreP2.Proofs.G23 LegendreP2.Interval

structure Slab where
  lo : ℚ
  hi : ℚ
  top : ℕ
  nMin : ℕ
  deriving DecidableEq, Repr

structure MarkBucket where
  first : ℕ
  last : ℕ
  t : ℚ
  w : ℚ
  deriving DecidableEq, Repr

def Slab.Bounds (s : Slab) (n : ℕ) : Prop :=
  (s.lo : ℝ) ≤ logX n ∧ logX n ≤ (s.hi : ℝ)

def Slab.CoversCell (s : Slab) (i : TagIndex) (j : Fin (cellCount i)) : Prop :=
  s.lo ≤ cellLeft i j.val ∧ cellLeft i (j.val + 1) ≤ s.hi

instance (s : Slab) (i : TagIndex) (j : Fin (cellCount i)) : Decidable (s.CoversCell i j) := by
  unfold Slab.CoversCell
  infer_instance

theorem bounds_of_cell {s : Slab} {i : TagIndex} {j : Fin (cellCount i)} {n : ℕ}
    (hc : s.CoversCell i j) (hn : InCell i j n) : s.Bounds n :=
  ⟨(Rat.cast_le.mpr hc.1).trans hn.1, hn.2.trans (Rat.cast_le.mpr hc.2)⟩

def Slab.Valid (s : Slab) (r : BandRow) (prec : ℕ) : Prop :=
  0 < s.lo ∧ 0 < r.tau ∧ 0 ≤ r.b ∧
    (expPoint prec (r.b * r.tau * s.hi)).hi ≤ s.top ∧
    (s.nMin : ℚ) ≤ (expPoint prec (s.lo / 2)).lo

instance (s : Slab) (r : BandRow) (prec : ℕ) : Decidable (s.Valid r prec) := by
  unfold Slab.Valid
  infer_instance

def MarkBucket.Valid (b : MarkBucket) (r : BandRow) (s : Slab) (prec : ℕ) : Prop :=
  0 ≤ b.t ∧ r.a ≤ b.t ∧
    (expPoint prec (b.t * r.tau * s.hi)).hi ≤ b.first ∧
    (b.last : ℚ) < (expPoint prec (r.b * r.tau * s.lo)).lo ∧
    0 ≤ b.w ∧ b.w ≤ r.U - r.V ∧ b.w ≤ b.t - r.V ∧
    0 ≤ r.curve * 9 * (r.U - 1 / 3) ∧ b.w ≤ r.curve * 9 * (r.U - 1 / 3) * b.t ^ 2

instance (b : MarkBucket) (r : BandRow) (s : Slab) (prec : ℕ) :
    Decidable (b.Valid r s prec) := by
  unfold MarkBucket.Valid
  infer_instance

private theorem kernel_top (r : BandRow) (n : ℕ) :
    (r.kernel n).Z = Real.exp ((r.b : ℝ) * r.tau * logX n) := by
  change Real.exp _ ^ (r.b : ℝ) = _
  rw [← Real.exp_mul]
  congr 1
  ring

private theorem kernel_bottom (r : BandRow) (n : ℕ) :
    (r.kernel n).z = Real.exp ((r.a : ℝ) * r.tau * logX n) := by
  change Real.exp _ ^ (r.a : ℝ) = _
  rw [← Real.exp_mul]
  congr 1
  ring

theorem slab_bounds {r : BandRow} {s : Slab} {prec n : ℕ}
    (hs : s.Valid r prec) (hn : 1 ≤ n) (hL : s.Bounds n) :
    (r.kernel n).Z ≤ (s.top : ℝ) ∧ (s.nMin : ℝ) ≤ n := by
  obtain ⟨_, ht, hb, hu, hl⟩ := hs
  have ht' := Rat.cast_pos (K := ℝ) |>.mpr ht
  have hb' := Rat.cast_nonneg (K := ℝ) |>.mpr hb
  constructor
  · rw [kernel_top]
    have he := (expPoint_sound prec (r.b * r.tau * s.hi)).2
    push_cast at he
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL.2 (by positivity))).trans
      (he.trans (by exact_mod_cast hu))
  · have he := (expPoint_sound prec (s.lo / 2)).1
    push_cast at he
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have heq : Real.exp (logX n / 2) = n := by
      rw [logX, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
        Real.exp_log hn']
    rw [← heq]
    exact (show (s.nMin : ℝ) ≤ _ by exact_mod_cast hl).trans <|
      he.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hL.1 (by norm_num)))

theorem mark_bucket_sound {r : BandRow} {s : Slab} {b : MarkBucket} {prec n p : ℕ}
    (hs : s.Valid r prec) (hb : b.Valid r s prec) (hL : s.Bounds n)
    (hp : p.Prime) (hl : b.first ≤ p) (hu : p ≤ b.last) :
    p.Prime ∧ (r.kernel n).z ≤ (p : ℝ) ∧ (p : ℝ) < (r.kernel n).Z ∧
      0 ≤ (b.w : ℝ) ∧ (b.w : ℝ) ≤ (r.kernel n).w p := by
  obtain ⟨hlo, hτ, hbpos, _, _⟩ := hs
  obtain ⟨ht, ha, hfirst, hlast, hw0, hW, hlin, hcoef, hquad⟩ := hb
  have htR : 0 ≤ (b.t : ℝ) := Rat.cast_nonneg.mpr ht
  have hbR : 0 ≤ (r.b : ℝ) := Rat.cast_nonneg.mpr hbpos
  have hτR : 0 < (r.tau : ℝ) := Rat.cast_pos.mpr hτ
  have hlog := (Rat.cast_pos.mpr hlo).trans_le hL.1
  have hD : 0 < (r.tau : ℝ) * logX n := mul_pos hτR hlog
  have hcut : Real.exp ((b.t : ℝ) * r.tau * logX n) ≤ (p : ℝ) := by
    have he := (expPoint_sound prec (b.t * r.tau * s.hi)).2
    push_cast at he
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL.2 (by positivity))).trans <|
      he.trans ((show _ ≤ (b.first : ℝ) by exact_mod_cast hfirst).trans (by exact_mod_cast hl))
  refine ⟨hp, ?_, ?_, Rat.cast_nonneg.mpr hw0, ?_⟩
  · rw [kernel_bottom]
    apply le_trans _ hcut
    apply Real.exp_le_exp.mpr
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right (Rat.cast_le.mpr ha) hD.le
  · rw [kernel_top]
    have he := (expPoint_sound prec (r.b * r.tau * s.lo)).1
    push_cast at he
    exact (Nat.cast_le.mpr hu).trans_lt <|
      (show (b.last : ℝ) < _ by exact_mod_cast hlast).trans_le <|
        he.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL.1 (by positivity)))
  · let x := Real.log p / Real.log (r.kernel n).D
    have hx : (b.t : ℝ) ≤ x := by
      change _ ≤ Real.log p / Real.log (Real.exp ((r.tau : ℝ) * logX n))
      rw [Real.log_exp, le_div_iff₀ hD, ← mul_assoc]
      exact (Real.le_log_iff_exp_le (by exact_mod_cast hp.pos)).2 hcut
    change (b.w : ℝ) ≤ min ((r.U : ℝ) - r.V)
      (min (x - r.V) ((r.curve : ℝ) * 9 * ((r.U : ℝ) - 1 / 3) * x ^ 2))
    have hc := (Rat.cast_nonneg (K := ℝ)).mpr hcoef
    have hw := (Rat.cast_le (K := ℝ)).mpr hquad
    push_cast at hc hw
    exact le_min (by exact_mod_cast hW) <| le_min
      ((show (b.w : ℝ) ≤ (b.t : ℝ) - r.V by exact_mod_cast hlin).trans
        (sub_le_sub_right hx _))
      (hw.trans <| mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htR hx 2) hc)

end LegendreP2.Proofs.H23
