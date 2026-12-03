import MixedPhysical
import S9High.MixedAxis
import S9High.OpenTree

namespace LegendreP2.Proofs.S8Mixed
open LegendreP2.Skeleton G25 Finset
noncomputable section

def bilinear (S T : Finset ℕ) (a b : ℕ → ℝ) (F : ℕ → ℕ → ℝ) :=
  ∑ d ∈ S, ∑ e ∈ T, a d*b e*F d e

def err (r : BandRow) (n q : ℕ) (d e : ℕ) :=
  latticeError ((n:ℝ)^2) (2*n) ((q*d.lcm e:ℕ):ℝ) 0 r.delta

private theorem flip (S T : Finset ℕ) (a b : ℕ → ℝ) (F : ℕ → ℕ → ℝ) (sym : ∀ d e, F d e=F e d) :
    bilinear S T a b F=bilinear T S b a F := by
  unfold bilinear
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro d _
  rw [sym d e,mul_comm (a d)]

private theorem remove (U S T : Finset ℕ) (sub : T⊆S) (a b : ℕ → ℝ) (F : ℕ → ℕ → ℝ) :
    bilinear U S a (supported T b) F=bilinear U T a b F := by
  classical
  unfold bilinear
  apply sum_congr rfl
  intro d _
  rw [←Finset.sum_subset sub (f:=fun e=>a d*supported T b e*F d e) (by intro e _ h;simp [supported,h])]
  exact sum_congr rfl (fun e he=>by simp [supported,he])

private theorem phase_bilinear (sq : SelbergAPI) (r : BandRow) (n q : ℕ) (S : Finset ℕ) (w : ℕ→ℝ) :
    phase r n q S w=bilinear S S w w (err r n q) := by
  unfold phase bilinear err
  exact (sq.lcm S w (fun d=>latticeError ((n:ℝ)^2) (2*n) ((q*d:ℕ):ℝ) 0 r.delta)).symm

/-- Exact signed expansion in the physical window. Both diagonal terms are the project's original square phases. -/
theorem phase_eq (sq : SelbergAPI) (r : BandRow) (n q : ℕ) (S T : Finset ℕ) (sub : T⊆S) (α : ℝ) :
    phase r n q S (blend S T α) = (1-α)^2*squarePhase r n q S+
      2*α*(1-α)*bilinear S T (selbergCoeff S) (selbergCoeff T) (err r n q)+α^2*squarePhase r n q T := by
  let w := selbergCoeff S
  let z := selbergCoeff T
  let u := supported T z
  let F := err r n q
  have sym (d e : ℕ) : F d e=F e d := by simp [F,err,Nat.lcm_comm]
  have exp : bilinear S S (blend S T α) (blend S T α) F =
      (1-α)^2*bilinear S S w w F+α*(1-α)*bilinear S S w u F+
      α*(1-α)*bilinear S S u w F+α^2*bilinear S S u u F := by
    unfold bilinear
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    exact sum_congr rfl (fun d _=> sum_congr rfl (fun e _=>by dsimp [w,z,u,blend];ring))
  have diag : bilinear S S u u F=bilinear T T z z F := by
    rw [remove S S T sub u z F,flip S T u z F sym,remove T S T sub z z F]
  change phase r n q S (blend S T α) = (1-α)^2*phase r n q S w + 2*α*(1-α)*bilinear S T w z F + α^2*phase r n q T z
  rw [phase_bilinear sq,phase_bilinear sq,phase_bilinear sq]
  change bilinear S S (blend S T α) (blend S T α) F = _
  rw [exp,diag,flip S S u w F sym,remove S S T sub w z F]
  ring

/-- The q*LCM lattice simultaneously admits the hard and the smoothed cross-term charges. -/
theorem error_cap (r : BandRow) (n q : ℕ) (hn : 0<n) (hq : 0<q)
    (hd : 0<(r.delta:ℝ) ∧ (r.delta:ℝ)≤1/2) (A B : ℝ) (d e : ℕ) (dp : 0<d) (ep : 0<e)
    (da : (d:ℝ)≤A) (eb : (e:ℝ)≤B) :
    |err r n q d e| ≤ min 1 ((q:ℝ)*(A*B)/(4*r.delta*(2*n))) := by
  have h := G16.lattice_smooth ((n:ℝ)^2) (2*n) ((q*d.lcm e:ℕ):ℝ) 0 r.delta
    (by positivity) (Nat.cast_pos.mpr (Nat.mul_pos hq (Nat.lcm_pos dp ep))) hd
  refine h.trans (min_le_min_left _ ?_)
  have de : ((d.lcm e:ℕ):ℝ) ≤ (d:ℝ)*e := by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos dp ep) (Nat.lcm_dvd_mul d e)
  rw [Nat.cast_mul]
  have pd : 0 ≤ 4*(r.delta:ℝ)*(2*n) := by have := hd.1;positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (de.trans
    (mul_le_mul da eb (Nat.cast_nonneg e) ((Nat.cast_nonneg d).trans da))) (Nat.cast_nonneg q)) pd

def axisPrice (R G : ℝ) := ((9/4)*R+30*Real.sqrt R)/G

theorem phase_le (sq : SelbergAPI) (r : BandRow) (n q : ℕ) (hn : 0<n) (hq : 0<q)
    (hd : 0<(r.delta:ℝ) ∧ (r.delta:ℝ)≤1/2) (S T : Finset ℕ) (sub : T⊆S) (hs : divClosed S) (ht : divClosed T)
    (A B α g₁ g₂ d₁ d₂ : ℝ) (hA : 0≤A) (hB : 0≤B) (hα : 0≤α ∧ α≤1)
    (sA : ∀ d∈S, (d:ℝ)≤A) (tB : ∀ e∈T, (e:ℝ)≤B)
    (gp₁ : 0<g₁) (gS : g₁≤gram S) (gp₂ : 0<g₂) (gT : g₂≤gram T)
    (big : squarePhase r n q S≤d₁) (small : squarePhase r n q T≤d₂) :
    phase r n q S (blend S T α) ≤ (1-α)^2*d₁+2*α*(1-α)*(axisPrice A g₁*axisPrice B g₂*
      min 1 ((q:ℝ)*(A*B)/(4*r.delta*(2*n))))+α^2*d₂ := by
  have ax (U : Finset ℕ) (h : divClosed U) (R G : ℝ) (r0 : 0≤R) (p : 0<G) (g : G≤gram U)
      (size : ∀ d∈U, (d:ℝ)≤R) : ∑ d∈U, |selbergCoeff U d| ≤ axisPrice R G := by
    apply (le_div_iff₀ p).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right g (sum_nonneg fun _ _=>abs_nonneg _)).trans (absoluteAxis_cap U h R r0 size)
  have z : 0 ≤ min 1 ((q:ℝ)*(A*B)/(4*r.delta*(2*n))) := by have := hd.1;positivity
  have c := cross S T (selbergCoeff S) (selbergCoeff T) (err r n q) _ (fun d dm e em=>
    error_cap r n q hn hq hd A B d e (hs.2.1 d dm).1 (ht.2.1 e em).1 (sA d dm) (tB e em))
  have bounded := ((le_abs_self _).trans c).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (ax S hs A g₁ hA gp₁ gS sA) (ax T ht B g₂ hB gp₂ gT tB) (sum_nonneg fun _ _=>abs_nonneg _)
      ((sum_nonneg fun _ _=>abs_nonneg _).trans (ax S hs A g₁ hA gp₁ gS sA))) z)
  rw [phase_eq sq r n q S T sub α]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left big (sq_nonneg _))
    (mul_le_mul_of_nonneg_left bounded (mul_nonneg (by linarith [hα.1]) (sub_nonneg.mpr hα.2))))
    (mul_le_mul_of_nonneg_left small (sq_nonneg _))

#print axioms phase_eq
#print axioms phase_le
end
end LegendreP2.Proofs.S8Mixed
