import LegendreP2.Primes.FiniteLog

/-! Each real grid endpoint has a checked box for log and for log(log).
Outward rounding to seven decimal places keeps the second pair of series small. -/
namespace LegendreP2.Primes

structure GridPoint where
  x : ℕ
  k : ℕ
  j : ℕ
  l : ℕ
  d : ℕ
  h : ℕ
  deriving Repr

namespace GridPoint

def lLo (p : GridPoint) : ℚ := (p.l : ℚ)/10000000
def lHi (p : GridPoint) : ℚ := (p.l+3 : ℚ)/10000000
def dLo (p : GridPoint) : ℚ := (p.d : ℚ)/10000000
def dHi (p : GridPoint) : ℚ := (p.d+4 : ℚ)/10000000

def logsOK (p : GridPoint) : Bool :=
  let y := (p.x:ℚ)/2^p.k
  let a := p.lLo/2^p.j
  let b := p.lHi/2^p.j
  let lx := scaledLogBounds p.k 12 y
  let ll := scaledLogBounds p.j 12 a
  let lu := scaledLogBounds p.j 12 b
  decide (1 ≤ y ∧ 1 ≤ a ∧ 1 ≤ b ∧ 0 < p.lLo ∧
    p.lLo ≤ lx.1 ∧ lx.2 ≤ p.lHi ∧ p.dLo ≤ ll.1 ∧ lu.2 ≤ p.dHi)

def LogBoxes (p : GridPoint) : Prop :=
  (p.lLo : ℝ) ≤ Real.log p.x ∧ Real.log p.x ≤ (p.lHi : ℝ) ∧
  (p.dLo : ℝ) ≤ Real.log (Real.log p.x) ∧ Real.log (Real.log p.x) ≤ (p.dHi : ℝ)

private theorem scaled_box {v lo hi : ℚ} (k : ℕ) (hy : 1 ≤ v/2^k)
    (hl : lo ≤ (scaledLogBounds k 12 (v/2^k)).1)
    (hu : (scaledLogBounds k 12 (v/2^k)).2 ≤ hi) :
    (lo : ℝ) ≤ Real.log (v:ℝ) ∧ Real.log (v:ℝ) ≤ (hi:ℝ) := by
  have hb := scaledLogBounds_correct k 12 (v/2^k) hy
  have he : (2:ℝ)^k * ((v/2^k : ℚ) : ℝ) = (v:ℝ) := by push_cast; field_simp
  rw [he] at hb
  exact ⟨(by exact_mod_cast hl : (lo:ℝ) ≤ _).trans hb.1,
    hb.2.trans (by exact_mod_cast hu)⟩

theorem logsOK_sound {p : GridPoint} (hp : p.logsOK = true) : p.LogBoxes := by
  unfold logsOK at hp
  simp only [decide_eq_true_eq] at hp
  obtain ⟨hy,ha,hb,hpos,h₁,h₂,h₃,h₄⟩ := hp
  have hx := scaled_box p.k hy h₁ h₂
  have hl := (scaled_box p.j ha h₃ le_rfl).1
  have hu := (scaled_box p.j hb le_rfl h₄).2
  simp only [Rat.cast_natCast] at hx
  have hpos' : (0:ℝ) < p.lLo := by exact_mod_cast hpos
  exact ⟨hx.1, hx.2, hl.trans (Real.log_le_log hpos' hx.1),
    (Real.log_le_log (hpos'.trans_le hx.1) hx.2).trans hu⟩

end GridPoint

theorem log_threshold_boxes :
    (146389764:ℝ)/10^7 ≤ Real.log 2278383 ∧ Real.log 2278383 ≤ (146389767:ℝ)/10^7 ∧
    (26836873:ℝ)/10^7 ≤ Real.log (Real.log 2278383) ∧
      Real.log (Real.log 2278383) ≤ (26836877:ℝ)/10^7 := by
  let p : GridPoint := ⟨2278383,21,3,146389764,26836873,0⟩
  have h := GridPoint.logsOK_sound (p := p) (by decide +kernel)
  norm_num [GridPoint.LogBoxes, GridPoint.lLo, GridPoint.lHi, GridPoint.dLo,
    GridPoint.dHi, p] at h ⊢
  exact h

end LegendreP2.Primes
