import LegendreP2.Interval.Log
import Batteries.Tactic.OpenPrivate
import LegendreP2.Interval.Exp

namespace LegendreP2.Proofs.S8FastLog
open LegendreP2.Interval
open private pointLog pointLog_sound nearLog nearLog_sound from LegendreP2.Interval.Log
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def anchor (j : Fin 65) : ℚ := (64+j.val)/64
def scale : ℚ := 1000000000000
def digits : Array ℕ := #[0, 15504186535, 30771658666, 45809536031, 60624621816, 75223421237, 89612158689, 103796793681, 117783035656, 131576357788, 145182009844, 158605030176, 171850256926, 184922338494, 197825743329, 210564769107, 223143551314, 235566071312, 247836163904, 259957524436, 271933715483, 283768173130, 295464212893, 307025035294, 318453731118, 329753286372, 340926586970, 351976423157, 362905493689, 373716409793, 384411698910, 394993808240, 405465108108, 415827895143, 426084395310, 436236766774, 446287102628, 456237433481, 466089729924, 475845904869, 485507815781, 495077266797, 504556010752, 513945751102, 523248143764, 532464798869, 541597282432, 550647117952, 559615787935, 568504735352, 577315365034, 586049045003, 594707107746, 603290851438, 611801541105, 620240409751, 628608659422, 636907462237, 645137961373, 653301272012, 661398482245, 669430653942, 677398823591, 685304003098, 693147180559]
def low (j : Fin 65) : ℚ := ((digits[j.val]?.getD 0:ℕ):ℚ)/scale-1/scale
def high (j : Fin 65) : ℚ := ((digits[j.val]?.getD 0:ℕ):ℚ)/scale+2/scale

private theorem verified : ∀ j : Fin 65,
    low j ≤ (pointLog 15 (anchor j)).lo ∧ (pointLog 15 (anchor j)).hi ≤ high j := by decide +kernel

private theorem anchor_sound (j : Fin 65) : (low j:ℝ) ≤ Real.log (anchor j) ∧ Real.log (anchor j) ≤ (high j:ℝ) := by
  have h := pointLog_sound 15 (q:=anchor j) (by unfold anchor; positivity)
  exact ⟨(Rat.cast_le.mpr (verified j).1).trans h.1,h.2.trans (Rat.cast_le.mpr (verified j).2)⟩

def index (n : ℕ) : Fin 65 := ⟨min 63 ((64*n)/(2^n.log2)-64),by omega⟩
def rest (n : ℕ) : ℚ := (n:ℚ)/((2:ℚ)^n.log2*anchor (index n))

/-- A small logarithm of a rational near one is the sole variable power series. -/
def box (n : ℕ) : Box :=
  let j := index n
  let k := n.log2
  let q := rest n
  if 1≤q then
    let s := nearLog 2 q
    ⟨k*low 64+low j+s.lo,k*high 64+high j+s.hi⟩
  else pointLog 14 n

theorem sound (n : ℕ) (hn : 0<n) : Real.log (n:ℝ) ∈ box n := by
  unfold box
  dsimp only
  split
  next h =>
    let k := n.log2
    let j := index n
    have an : (0:ℚ)<anchor j := by unfold anchor; positivity
    have nn : (0:ℝ)<n := Nat.cast_pos.mpr hn
    have a : (0:ℝ)<(anchor j:ℝ) := Rat.cast_pos.mpr an
    have restOk := nearLog_sound 2 h
    have anchorTwo : anchor 64=2 := by decide +kernel
    have t := anchor_sound 64
    rw [anchorTwo] at t
    push_cast at t
    have m := anchor_sound j
    have id : Real.log (n:ℝ) = (k:ℝ)*Real.log 2 + Real.log (anchor j) + Real.log (rest n) := by
      dsimp [rest,k,j]
      push_cast
      rw [Real.log_div nn.ne' (mul_pos (by positivity) a).ne',Real.log_mul (by positivity) a.ne',Real.log_pow]
      ring
    change ((k*low 64+low j+(nearLog 2 (rest n)).lo:ℚ):ℝ) ≤ _ ∧ _ ≤ ((k*high 64+high j+(nearLog 2 (rest n)).hi:ℚ):ℝ)
    push_cast
    rw [id]
    exact ⟨add_le_add (add_le_add (mul_le_mul_of_nonneg_left t.1 (Nat.cast_nonneg _)) m.1) restOk.1,
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left t.2 (Nat.cast_nonneg _)) m.2) restOk.2⟩
  next => simpa using pointLog_sound 14 (q:=(n:ℚ)) (by exact_mod_cast hn)

/-- The older exponential comparison covers tighter pre-existing input bounds. -/
def lower (n : ℕ) (l : ℚ) : Prop := l ≤ (box n).lo ∨ (expPoint 16 l).hi ≤ (n:ℚ)
def upper (n : ℕ) (h : ℚ) : Prop := (box n).hi ≤ h ∨ (n:ℚ) ≤ (expPoint 16 h).lo
instance (n : ℕ) (l : ℚ) : Decidable (lower n l) := inferInstanceAs (Decidable (_ ∨ _))
instance (n : ℕ) (h : ℚ) : Decidable (upper n h) := inferInstanceAs (Decidable (_ ∨ _))

theorem lower_sound {n : ℕ} {l : ℚ} (hn : 0<n) (c : lower n l) : (l:ℝ)≤Real.log n := by
  rcases c with h|h
  · exact (Rat.cast_le.mpr h).trans (sound n hn).1
  · have b := (expPoint_sound 16 l).2.trans ((Rat.cast_le (K:=ℝ)).mpr h)
    push_cast at b
    simpa using Real.log_le_log (Real.exp_pos _) b

theorem upper_sound {n : ℕ} {l : ℚ} (hn : 0<n) (c : upper n l) : Real.log n≤(l:ℝ) := by
  rcases c with h|h
  · exact (sound n hn).2.trans (Rat.cast_le.mpr h)
  · have b := ((Rat.cast_le (K:=ℝ)).mpr h).trans (expPoint_sound 16 l).1
    push_cast at b
    exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hn)).mpr b

#print axioms sound
#print axioms lower_sound
#print axioms upper_sound
end LegendreP2.Proofs.S8FastLog
