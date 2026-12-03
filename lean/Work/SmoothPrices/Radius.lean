import SmoothPrices.MainPrice
import SmoothPrices.RealGram
import LegendreP2.Proofs.Q7.PairPrice
namespace K1Next.SmoothPrices
open LegendreP2.Skeleton LegendreP2.Proofs Q7 LegendreP2.Interval Real
noncomputable section
set_option maxHeartbeats 0

structure Radius where
  g : ℚ
  off : ℚ
  F : ℚ
  N : ℕ
  K : ℕ
def Radius.gap (w : Radius) (r : BandRow) (u : ℚ) := (2*w.g+u)*r.tau-1/2
def Radius.ok (w : Radius) (r : BandRow) (hi u : ℚ) : Prop :=
  let z0 := w.g*(r.tau*r.lo)+w.off
  let z1 := w.g*(r.tau*hi)+w.off
  let gap := w.gap r u
  0 ≤ w.g ∧ 2 ≤ w.N ∧ 0 ≤ w.F ∧ (w.N:ℚ) ≤ (expPoint 16 z0).lo ∧
  (expPoint 16 z1).hi+1 ≤ (10000:ℚ)^(w.K+1) ∧
  (expPoint 18 (max (gap*r.lo) (gap*hi)+2*w.off)).hi ≤ 2*w.F
instance (w : Radius) (r : BandRow) (hi u : ℚ) : Decidable (w.ok r hi u) := by
  unfold Radius.ok;infer_instance

theorem Radius.bounds {r : BandRow} {hi u : ℚ} (w : Radius) (ok : w.ok r hi u)
    {n q : ℕ} (facts : RowFacts r hi n) (qu : (q:ℝ) ≤ r.cut n u) :
    let x := (r.tau:ℝ)*logX n
    let R := exp ((w.g:ℝ)*x+w.off)
    (w.N:ℝ) ≤ R ∧ R+1 ≤ (10000:ℝ)^(w.K+1) ∧ R^2*q ≤ 2*n*w.F := by
  obtain ⟨gp,two,f0,n0,top,fee⟩ := ok
  let L := logX n
  let x := (r.tau:ℝ)*L
  let R := exp ((w.g:ℝ)*x+w.off)
  have lo : (r.tau:ℝ)*r.lo ≤ x := by simpa only [ellLo,Rat.cast_mul,x,L] using facts.ell_lo
  have high : x ≤ (r.tau:ℝ)*hi := by simpa only [Rat.cast_mul,x,L] using facts.ell_hi
  have g := (Rat.cast_nonneg (K:=ℝ)).mpr gp
  have lower := (expPoint_sound 16 (w.g*(r.tau*r.lo)+w.off)).1
  have upper := (expPoint_sound 16 (w.g*(r.tau*hi)+w.off)).2
  have f := (expPoint_sound 18 (max (w.gap r u*r.lo) (w.gap r u*hi)+2*w.off)).2
  have c0 := (Rat.cast_le (K:=ℝ)).mpr n0
  have c1 := (Rat.cast_le (K:=ℝ)).mpr top
  have c2 := (Rat.cast_le (K:=ℝ)).mpr fee
  push_cast at lower upper f c0 c1 c2
  have first : (w.N:ℝ) ≤ R := c0.trans (lower.trans (exp_le_exp.mpr
    (add_le_add (mul_le_mul_of_nonneg_left lo g) le_rfl)))
  have last : R ≤ (expPoint 16 (w.g*(r.tau*hi)+w.off)).hi :=
    (exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_left high g) le_rfl)).trans upper
  refine ⟨first,(add_le_add last le_rfl).trans c1,?_⟩
  have sub : (w.gap r u:ℝ)*L ≤ max ((w.gap r u:ℝ)*r.lo) ((w.gap r u:ℝ)*hi) := by
    rcases le_total 0 (w.gap r u:ℝ) with pos|neg
    · exact (mul_le_mul_of_nonneg_left (facts.contains.2 hi facts.hi) pos).trans (le_max_right ..)
    · exact (mul_le_mul_of_nonpos_left facts.contains.1 neg).trans (le_max_left ..)
  have expcap : exp ((w.gap r u:ℝ)*L+2*w.off) ≤ 2*w.F :=
    (exp_le_exp.mpr (add_le_add sub le_rfl)).trans (f.trans c2)
  have id : R^2*r.cut n u = n*exp ((w.gap r u:ℝ)*L+2*w.off) := by
    rw [Q7.cut_eq_exp,←Q7.exp_half_logX n facts.hn]
    dsimp [R,x,L,Radius.gap]
    push_cast
    rw [sq,←Real.exp_add,←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  calc R^2*q ≤ R^2*r.cut n u := mul_le_mul_of_nonneg_left qu (sq_nonneg R)
       _ = n*exp ((w.gap r u:ℝ)*L+2*w.off) := id
       _ ≤ n*(2*w.F) := mul_le_mul_of_nonneg_left expcap (Nat.cast_nonneg _)
       _ = _ := by ring
#print axioms Radius.bounds
end
end K1Next.SmoothPrices
