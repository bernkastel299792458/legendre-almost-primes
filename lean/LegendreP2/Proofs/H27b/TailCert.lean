import LegendreP2.Proofs.H27b.TailTerms
import Mathlib.Analysis.Complex.ExponentialBounds

/-! S5 ASSEMBLY §4. Check a rational cell tariff at 950, paying all
geometric, harmonic and square-root growth on the entire closed ray. -/
namespace LegendreP2.Proofs.H27b.Tail
open LegendreP2.Interval
local instance : Add Expr := ⟨Expr.add⟩
local instance : Sub Expr := ⟨Expr.sub⟩
local instance : Mul Expr := ⟨Expr.mul⟩
local instance (n : ℕ) : OfNat Expr n := ⟨Expr.lit n⟩

private def env (_ : ℕ) : Box := Box.point 0

private theorem known (i : ℕ) : parameter i ∈ env i := by
  simpa only [parameter,env,Rat.cast_zero] using Box.point_sound 0
private def repeatSquare (e : Expr) : ℕ → Expr
  | 0 => e
  | n+1 => .ipow (repeatSquare e n) 2

private def expE (q : ℚ) := repeatSquare (.exp (.lit (q/1024))) 10

private theorem square_eq (e : Expr) (k : ℕ) :
    val (repeatSquare e k) = (val e)^(2^k : ℕ) := by
  induction k with
  | zero => simp [repeatSquare]
  | succ k ih =>
    change val (repeatSquare e k) ^ (2:ℤ) = _
    rw [show (2:ℤ) = (2:ℕ) by rfl, zpow_natCast, ih, ← pow_mul, pow_succ]

private theorem exp_eq (q : ℚ) : val (expE q) = Real.exp (q:ℝ) := by
  rw [expE, square_eq]
  change Real.exp (((q/1024:ℚ):ℝ)) ^ (1024:ℕ) = _
  rw [← Real.exp_nat_mul]
  push_cast
  congr 1
  ring

private def leftExpr (t : Term) : Expr :=
  t.C*950*(1-t.r*expE (-950*t.h))*(t.a+t.b*950)*
    .sqrt (t.u+t.v*950)*expE (-950*t.gap)

private theorem left_eq (t : Term) : val (leftExpr t) = t.value 950 := by
  change val t.C * ((950:ℚ):ℝ) * (((1:ℚ):ℝ) - val t.r * val (expE _)) *
    (val t.a + val t.b * ((950:ℚ):ℝ)) * Real.sqrt (val t.u + val t.v * ((950:ℚ):ℝ)) *
    val (expE _) = _
  rw [exp_eq,exp_eq]
  unfold Term.value shellRay
  push_cast
  ring_nf

private def posTest (e : Expr) (atMostOne := false) : Bool :=
  match e.eval 32 6 env with
  | none => false
  | some I => decide (0 ≤ I.lo ∧ (atMostOne = true → I.hi ≤ 1))

private theorem pos_sound {e : Expr} {b : Bool} (h : posTest e b = true) :
    0 ≤ val e ∧ (b = true → val e ≤ 1) := by
  unfold posTest at h
  split at h
  · contradiction
  next I hi =>
    obtain ⟨hl,hr⟩ := of_decide_eq_true h
    have hv := Expr.eval_sound 32 6 known e hi
    exact ⟨(Rat.cast_nonneg.mpr hl).trans hv.1, fun hb => hv.2.trans (by exact_mod_cast hr hb)⟩

private def upper (t : Term) : Option ℚ := do
  if !(decide (0 ≤ t.h ∧ 4 ≤ t.gap*950) && posTest t.C &&
      posTest t.r true && posTest t.a && posTest t.b && posTest t.u && posTest t.v) then
    none
  else
    let I ← (leftExpr t).eval 96 14 env
    pure I.hi

private theorem upper_sound {t : Term} {q : ℚ} (h : upper t = some q)
    (L : ℝ) (hL : 950 ≤ L) : t.value L ≤ (q:ℝ) := by
  unfold upper at h
  split at h
  · contradiction
  next tests =>
    simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at tests
    obtain ⟨⟨⟨⟨⟨⟨⟨hh,hg⟩,hC⟩,hr⟩,ha⟩,hb⟩,hu⟩,hv⟩ := tests
    obtain ⟨I, he, eq⟩ := Option.bind_eq_some_iff.mp h
    change some I.hi = some q at eq
    cases eq
    have hd := Expr.eval_sound 96 14 known (leftExpr t) he
    exact (shellRay_le_left (pos_sound hC).1 (pos_sound hr).1 ((pos_sound hr).2 rfl)
      (Rat.cast_nonneg.mpr hh) (pos_sound ha).1 (pos_sound hb).1
      (pos_sound hu).1 (pos_sound hv).1 (by norm_num : 0 < (950:ℝ)) hL
      (by exact_mod_cast hg)).trans ((left_eq t).symm.le.trans hd.2)

private def total : List Term → Option ℚ
  | [] => some 0
  | t :: ts => do return (← upper t) + (← total ts)

private theorem total_sound {ts : List Term} {q : ℚ} (h : total ts = some q)
    (L : ℝ) (hL : 950 ≤ L) : (ts.map fun t => t.value L).sum ≤ (q:ℝ) := by
  induction ts generalizing q with
  | nil => simp [total] at h; simp [← h]
  | cons t ts ih =>
    obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,hb,eq⟩ := Option.bind_eq_some_iff.mp rest
    change some (a+b) = some q at eq
    cases eq
    simpa only [List.map_cons,List.sum_cons,Rat.cast_add] using add_le_add
      (upper_sound ha L hL) (ih hb)

def check (marked : Bool) (c : G27.S5Cell) (fee : ℚ) : Bool :=
  inputsOK c && match total (terms marked c) with
    | some q => decide (q ≤ fee)
    | none => false

theorem check_sound {m : Bool} {c : G27.S5Cell} {fee : ℚ} (hc : check m c fee = true)
    (L : ℝ) (hL : 950 ≤ L) : charge m c L ≤ (fee:ℝ) := by
  obtain ⟨_,hq⟩ := Bool.and_eq_true_iff.mp hc
  split at hq
  next q h => exact (total_sound h L hL).trans (Rat.cast_le.mpr (of_decide_eq_true hq))
  contradiction

end LegendreP2.Proofs.H27b.Tail
