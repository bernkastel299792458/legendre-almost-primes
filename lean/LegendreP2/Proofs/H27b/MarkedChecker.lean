import LegendreP2.Proofs.G27.S5Columns
import LegendreP2.Proofs.G27.TightAbelCalc

/-! S5 ASSEMBLY §§2,4. Price the actual reciprocal-prime prefixes on a whole
row using signed Abel summation. One Fourier fee is stored per coarse block.
The endpoint errors carry between fine steps even at coarse boundaries. -/
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27

structure MarkedFine where
  lo : ℚ
  hi : ℚ
  mainNum : ℕ
  absNum : ℕ

structure MarkedBlock where
  fee : ℕ
  steps : List MarkedFine

structure MarkedStep where
  lo : ℚ
  hi : ℚ
  height : ℚ

def markedMoney (x : ℕ) : ℚ := x / 10^38

def markedSteps (book : S5Cell → MarkedBlock) (absCol : Bool) (c : S5Cell) : List MarkedStep :=
  (book c).steps.map fun s => ⟨s.lo, s.hi,
    if absCol then (if c.method.isAbsolute then markedMoney s.absNum else 0)
    else -markedMoney s.mainNum⟩

def markedErr (E a : ℚ) : ℚ :=
  let x := E * a
  (if 23 ≤ x then 21/100 else 1) / x^3

def markedCeil (x : ℚ) : ℚ := (⌈x * 10^38⌉ : ℤ) / (10^38 : ℚ)

private theorem ceil_ge (x : ℚ) : x ≤ markedCeil x :=
  (le_div_iff₀ (by norm_num : (0:ℚ) < 10^38)).2 (Int.le_ceil _)

def markedCap (E : ℚ) (prev last : ℚ) : List MarkedStep → ℚ
  | [] => markedCeil (|prev| * markedErr E last)
  | s :: rest => markedCeil (tightArea s.lo s.hi s.height +
      |prev-s.height| * markedErr E s.lo) + markedCap E s.height last rest

def markedFit (E a stop : ℚ) : List MarkedStep → Bool
  | [] => decide (a = stop ∧ 11 ≤ E*a ∧ 0 < a)
  | s :: rest => decide (a = s.lo ∧ 0 < a ∧ a < s.hi ∧ 11 ≤ E*a) &&
      markedFit E s.hi stop rest

noncomputable def markedPrefixH (r : BandRow) (n : ℕ) (a : ℚ) :=
  LegendreInputs.Hleft (r.cut n a)

private noncomputable def center (r : BandRow) (n : ℕ) :=
  Real.log ((r.tau:ℝ) * logX n) + LegendreInputs.mertensConstant

theorem knot (pe : LegendreInputs.PrimeEstimates) (i : S5Index) (n : ℕ)
    (hc : (s5Row i).Contains (logX n)) (a : ℚ) (ha : 0 < a)
    (hx : 11 ≤ (s5Row i).lo*(s5Row i).tau*a) :
    |markedPrefixH (s5Row i) n a - Real.log (a : ℝ) - center (s5Row i) n| ≤
      (markedErr ((s5Row i).lo*(s5Row i).tau) a : ℝ) := by
  let r := s5Row i
  let ell := (r.tau:ℝ) * logX n
  let x := r.lo*r.tau*a
  have hτ : (0:ℝ) < r.tau := Rat.cast_pos.mpr (s5Frozen i).tau
  have hL : 0 < logX n := (Rat.cast_pos.mpr (s5Frozen i).lo).trans_le hc.1
  have he : 0 < ell := mul_pos hτ hL
  have har := Rat.cast_pos (K := ℝ) |>.mpr ha
  have hxp : (0:ℝ) < (x:ℝ) := Rat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hx)
  have hxl : (x:ℝ) ≤ (a:ℝ)*ell := by
    dsimp [x,ell]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc.1 hτ.le) har.le]
  have hcut : r.cut n a = Real.exp ((a:ℝ)*ell) := by
    change Real.exp ((r.tau:ℝ)*logX n) ^ (a:ℝ) = _
    rw [← Real.exp_mul, mul_comm]
  have tier (s c : ℚ) (hs : s ≤ x) (hp : 0 ≤ c)
      (hb : LegendreInputs.endpointBudget (s:ℝ) (c:ℝ)) :
      |markedPrefixH r n a - Real.log (a:ℝ) - center r n| ≤ ((c / x^3 : ℚ) : ℝ) := by
    have h := hb (r.cut n a) (by rw [hcut]; exact Real.exp_le_exp.mpr ((Rat.cast_le.mpr hs).trans hxl))
    have eqc : LegendreInputs.center (r.cut n a) = Real.log (a:ℝ) + center r n := by
      rw [LegendreInputs.center,hcut,Real.log_exp,Real.log_mul har.ne' he.ne']
      dsimp [center,ell]
      ring
    rw [eqc, ← sub_sub, hcut, Real.log_exp] at h
    change |LegendreInputs.Hleft (r.cut n a) - _ - _| ≤ _
    rw [hcut, Rat.cast_div, Rat.cast_pow]
    exact h.trans (div_le_div_of_nonneg_left (Rat.cast_nonneg.mpr hp) (pow_pos hxp 3)
      (pow_le_pow_left₀ hxp.le hxl 3))
  change _ ≤ (((if 23 ≤ x then 21/100 else 1) / x^3 : ℚ) : ℝ)
  by_cases ht : 23 ≤ x
  · rw [ite_eq_left ht]
    apply tier 23 (21/100) ht (by norm_num)
    simpa using pe.h23
  · rw [ite_eq_right ht]
    apply tier 11 1 hx (by norm_num)
    simpa using pe.h11

private theorem area_ge {s : MarkedStep} (ha : 0 < s.lo) (hb : 0 < s.hi) :
    (s.height:ℝ) * (Real.log (s.hi:ℝ) - Real.log (s.lo:ℝ)) ≤
      (tightArea s.lo s.hi s.height : ℝ) := by
  have hl := tightLogBox_sound (div_pos hb ha)
  rw [Rat.cast_div, Real.log_div (Rat.cast_pos.mpr hb).ne' (Rat.cast_pos.mpr ha).ne'] at hl
  by_cases hh : 0 ≤ s.height
  · simpa only [tightArea, ite_eq_left hh, Rat.cast_mul] using
      mul_le_mul_of_nonneg_left hl.2 (Rat.cast_nonneg.mpr hh)
  · simpa only [tightArea, ite_eq_right hh, Rat.cast_mul] using
      mul_le_mul_of_nonpos_left hl.1 (Rat.cast_nonpos.mpr (le_of_not_ge hh))

private theorem mul_error {x e : ℝ} (h : |x| ≤ e) (t : ℚ) :
    (t : ℝ)*x ≤ ((|t| : ℚ) : ℝ)*e := by
  rw [Rat.cast_abs]
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left h (abs_nonneg _)))

noncomputable def markedTerm (r : BandRow) (n : ℕ) (s : MarkedStep) : ℝ :=
  (s.height:ℝ) * (markedPrefixH r n s.hi - markedPrefixH r n s.lo)

private theorem cap_sound (pe : LegendreInputs.PrimeEstimates) (i : S5Index) (n : ℕ)
    (hc : (s5Row i).Contains (logX n)) (a endPt prev : ℚ) (ss : List MarkedStep)
    (hf : markedFit ((s5Row i).lo*(s5Row i).tau) a endPt ss = true) :
    (ss.map (markedTerm (s5Row i) n)).sum +
      (prev:ℝ) * (markedPrefixH (s5Row i) n a - Real.log (a:ℝ) - center (s5Row i) n) ≤
      (markedCap ((s5Row i).lo*(s5Row i).tau) prev endPt ss : ℝ) := by
  let E := (s5Row i).lo*(s5Row i).tau
  induction ss generalizing a prev with
  | nil =>
    obtain ⟨rfl,hx,ha⟩ := of_decide_eq_true hf
    have h := mul_error (knot pe i n hc a ha hx) prev
    simpa [markedCap] using h.trans (Rat.cast_le (K := ℝ) |>.mpr
      (ceil_ge (|prev| * markedErr E a)) |> (by simpa only [Rat.cast_mul] using ·))
  | cons s ss ih =>
    simp only [markedFit,Bool.and_eq_true,decide_eq_true_eq] at hf
    obtain ⟨⟨rfl,ha,hab,hx⟩,hs⟩ := hf
    have ht := ih s.hi s.height hs
    have hj := mul_error (knot pe i n hc s.lo ha hx) (prev-s.height)
    rw [Rat.cast_sub] at hj
    have hr := Rat.cast_le (K := ℝ) |>.mpr (ceil_ge
      (tightArea s.lo s.hi s.height + |prev-s.height| * markedErr E s.lo))
    rw [Rat.cast_add,Rat.cast_mul] at hr
    simp only [List.map_cons,List.sum_cons,markedTerm,markedCap,Rat.cast_add]
    linarith only [ht, area_ge ha (ha.trans hab), hj, hr]

theorem s5AbelUpper (pe : LegendreInputs.PrimeEstimates) (i : S5Index) (n : ℕ)
    (hc : (s5Row i).Contains (logX n)) (a b cap : ℚ) (ss : List MarkedStep)
    (fit : markedFit ((s5Row i).lo*(s5Row i).tau) a b ss = true)
    (paid : markedCap ((s5Row i).lo*(s5Row i).tau) 0 b ss ≤ cap) :
    (ss.map (markedTerm (s5Row i) n)).sum ≤ (cap:ℝ) := by
  have hs := cap_sound pe i n hc a b 0 ss fit
  simp only [Rat.cast_zero,zero_mul,add_zero] at hs
  exact hs.trans (Rat.cast_le.mpr paid)

def markedCheck (i : S5Index) (book : S5Cell → MarkedBlock) : Bool :=
  let r := s5Row i
  let E := r.lo*r.tau
  let blocks := (s5Grid i).marked
  let main := blocks.flatMap (markedSteps book false)
  let absSteps := blocks.flatMap (markedSteps book true)
  markedFit E r.a r.b main && markedFit E r.a r.b absSteps &&
  decide (markedCap E 0 r.b main ≤ -(s5Caps i).markedMain ∧
    markedCap E 0 r.b absSteps ≤ (s5Caps i).markedAbs ∧
    (blocks.map fun c => if c.method.isAbsolute then 0 else markedMoney (book c).fee).sum ≤
      (s5Caps i).markedB)

noncomputable def markedModel (i : S5Index) (book : S5Cell → MarkedBlock) : S5Model :=
  let r := s5Row i
  let steps := fun (n : ℕ) (b : Bool) (c : S5Cell) =>
    ((markedSteps book b c).map (markedTerm r n)).sum
  ⟨fun _ => 0, fun n c => -(r.unitMass n * steps n false c),
    fun n c => r.unitMass n * (if c.method.isAbsolute then steps n true c else markedMoney (book c).fee)⟩

private theorem sum_blocks (r : BandRow) (n : ℕ) (bs : List S5Cell)
    (ss : S5Cell → List MarkedStep) :
    (bs.map fun c => r.unitMass n * ((ss c).map (markedTerm r n)).sum).sum =
      r.unitMass n * ((bs.flatMap ss).map (markedTerm r n)).sum := by
  induction bs with
  | nil => simp
  | cons c bs ih => simp only [List.map_cons,List.flatMap_cons,List.map_append,List.sum_append,
      List.sum_cons,ih,mul_add]

theorem markedCheck_sound (pe : LegendreInputs.PrimeEstimates) (i : S5Index)
    (book : S5Cell → MarkedBlock) (ok : markedCheck i book = true) :
    S5MarkedMain i (markedModel i book) ∧ ∀ b, S5MarkedError i (markedModel i book) b := by
  simp only [markedCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hf,he⟩,hm,ha,hb⟩ := ok
  let r := s5Row i
  let bs := (s5Grid i).marked
  have bound (b : Bool) (cap : ℚ) (n : ℕ) (hc : r.Contains (logX n))
      (fit : markedFit (r.lo*r.tau) r.a r.b (bs.flatMap (markedSteps book b)) = true)
      (paid : markedCap (r.lo*r.tau) 0 r.b (bs.flatMap (markedSteps book b)) ≤ cap) :
      (bs.map fun c => r.unitMass n * ((markedSteps book b c).map (markedTerm r n)).sum).sum ≤
        r.unitMass n * (cap:ℝ) := by
    rw [sum_blocks]
    have h := cap_sound pe i n hc r.a r.b 0 _ fit
    simp only [Rat.cast_zero,zero_mul,add_zero] at h
    exact mul_le_mul_of_nonneg_left (h.trans (Rat.cast_le.mpr paid)) (s5Mass_nonneg i n hc)
  constructor
  · intro n _ hc
    have h := bound false _ n hc hf hm
    simpa [markedModel, List.sum_neg, List.map_map, Function.comp_def, r, bs] using neg_le_neg h
  · intro absCol n _ hc
    cases absCol with
    | false =>
      have hs : ((bs.map fun c => if c.method.isAbsolute = false then
          (markedModel i book).error n c else 0).sum) = r.unitMass n *
          (((bs.map fun c => if c.method.isAbsolute then 0 else markedMoney (book c).fee).sum : ℚ) : ℝ) := by
        induction bs with
        | nil => simp
        | cons c cs ih =>
          simp only [List.map_cons,List.sum_cons,Rat.cast_add,mul_add,ih]
          congr 1
          cases h : c.method.isAbsolute <;> simp [markedModel,h,r]
      change _ ≤ r.unitMass n * ((s5Caps i).markedB:ℝ)
      exact hs.le.trans (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hb) (s5Mass_nonneg i n hc))
    | true =>
      have eqn (c : S5Cell) : (if c.method.isAbsolute = true then (markedModel i book).error n c else 0) =
          r.unitMass n * ((markedSteps book true c).map (markedTerm r n)).sum := by
        cases h : c.method.isAbsolute <;>
          simp [markedModel, markedSteps, markedTerm, h, List.map_map, Function.comp_def, r]
      change _ ≤ r.unitMass n * ((s5Caps i).markedAbs:ℝ)
      simpa only [eqn] using (show
        (bs.map fun c => if c.method.isAbsolute = true then (markedModel i book).error n c else 0).sum
          ≤ r.unitMass n * ((s5Caps i).markedAbs:ℝ) from by
        simpa only [eqn] using bound true _ n hc he ha)

end LegendreP2.Proofs.H27b
