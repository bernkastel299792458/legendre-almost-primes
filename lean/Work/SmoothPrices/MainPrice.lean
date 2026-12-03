import SmoothPrices.WindowTariffs
import SmoothPrices.OddMain
import SmoothPrices.Scalar
namespace K1Next.SmoothPrices
open LegendreP2.Skeleton LegendreP2.Proofs G28 Q7
noncomputable section
set_option maxHeartbeats 0

def rowOK (r : BandRow) (h : ℚ) : Prop :=
  0<r.tau ∧ 0<r.lo ∧ r.hi=some h ∧ 0<r.delta ∧ r.delta ≤ 1/2
instance (r : BandRow) (h : ℚ) : Decidable (rowOK r h) := by unfold rowOK;infer_instance

theorem facts {r : BandRow} {h : ℚ} (row : rowOK r h) {n : ℕ} (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) : RowFacts r h n :=
  ⟨hn,row.1,row.2.1,row.2.2.1,row.2.2.2,hc⟩

theorem normalized {r : BandRow} {n q : ℕ} {h m : ℚ} (row : RowFacts r h n)
    {A C E M : ℝ} (c0 : 0 ≤ C) (ca : C ≤ A) (m0 : 0 ≤ M)
    (rate : ((r.tau:ℝ)*logX n)*E ≤ M) (price : A*M ≤ (m:ℝ)) :
    C*(((1-(r.delta:ℝ))*(2*n)/q)*E) ≤ r.unitMass n*m/q := by
  let x := (r.tau:ℝ)*logX n
  have xp : 0<x := row.ell_pos
  have hδ : (r.delta:ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K:=ℝ)).mpr row.delta.2
  have mass : 0 ≤ (1-(r.delta:ℝ))*(2*n)/(q:ℝ) := by
    apply div_nonneg (mul_nonneg (by linarith) (by positivity)) (Nat.cast_nonneg _)
  have deep : C*(x*E) ≤ m := (mul_le_mul_of_nonneg_left rate c0).trans
    ((mul_le_mul_of_nonneg_right ca m0).trans price)
  have ub : C*E ≤ m/x := (le_div_iff₀ xp).mpr (by linarith only [deep])
  calc _ = ((1-(r.delta:ℝ))*(2*n)/q)*(C*E) := by ring
       _ ≤ ((1-(r.delta:ℝ))*(2*n)/q)*(m/x) := mul_le_mul_of_nonneg_left ub mass
       _ = _ := by unfold BandRow.unitMass; dsimp [x];ring

theorem squareMain {r : BandRow} {h rad cut : ℚ} (row : rowOK r h)
    (v : Rates) (ok : v.ok (r.tau*r.lo) (r.tau*h)) (phase : v.phase=0)
    (s : AbelStep) (m : ℚ) (valid : OnRow r fun n=>(r.kernel n).Valid)
    (s0 : 0 ≤ s.lo) (price : oddAmplitude r s.lo*(v.main+v.err) ≤ m)
    (gl : ∀ x : ℝ, ((ellLo r:ℚ):ℝ) ≤ x →
      (v.g:ℝ)*x+v.d ≤ gram (gramSupport (Real.exp (rad*x)) (Real.exp (cut*x)))) :
    OnRow r fun n=>∀ q∈LegendreInputs.primesLT (r.cut n s.hi),r.cut n s.lo ≤ (q:ℝ) →
    ((r.kernel n).W-(r.kernel n).w q)*(((1-(r.delta:ℝ))*(2*n)/q)*
      (1/gram (gramSupport (r.cut n rad) (r.cut n cut)))) ≤ r.unitMass n*m/q := by
  intro n hn hc q hq lower
  have f := facts row hn hc
  let x := (r.tau:ℝ)*logX n
  have G := gl x f.ell_lo
  rw [mul_comm (rad:ℝ) x,mul_comm (cut:ℝ) x] at G
  have rate := v.fund ok x _ f.ell_lo f.ell_hi G
  rw [phase] at rate
  simp only [Rat.cast_zero,zero_div,add_zero] at rate
  rw [Q7.cut_eq_exp,Q7.cut_eq_exp]
  apply normalized f (sub_nonneg.mpr (min_le_left _ _))
    (amplitude_le r n q s (valid n hn hc) (G22.mem_primesLT_iff.mp hq).1.pos s0 lower)
    (m0:=(Rat.cast_nonneg (K:=ℝ)).mpr (add_nonneg ok.2.2.2.2.2.2.1 ok.2.2.2.2.2.2.2.1)) rate
  exact_mod_cast price
#print axioms normalized
#print axioms squareMain
end
end K1Next.SmoothPrices
