import Mathlib.Tactic

namespace ClosedCusp.BernsteinPanels

def value {α : Type*} [Ring α] (a b c x : α) := a*x^2+b*x+c

def valid (a b c l h : ℚ) : Bool := decide
  (0 ≤ value a b c l ∧ 0 ≤ a*l*h + b*((l+h)/2) + c ∧ 0 ≤ value a b c h)

private theorem middle {a b c l h x : ℝ} (xl : l≤x) (xh : x≤h)
    (v0 : 0≤value a b c l) (v1 : 0≤a*l*h+b*((l+h)/2)+c)
    (v2 : 0≤value a b c h) : 0≤value a b c x := by
  by_cases eq : l=h
  · obtain rfl : x=l := by linarith
    exact v0
  have lt : l<h := lt_of_le_of_ne (xl.trans xh) eq
  have a0 := mul_nonneg (sq_nonneg (h-x)) v0
  have a1 := mul_nonneg (mul_nonneg (sub_nonneg.mpr xh) (sub_nonneg.mpr xl)) v1
  have a2 := mul_nonneg (sq_nonneg (x-l)) v2
  have e : (h-l)^2*value a b c x =
      (h-x)^2*value a b c l + 2*((h-x)*(x-l))*(a*l*h+b*((l+h)/2)+c)
      + (x-l)^2*value a b c h := by unfold value;ring
  have product : 0≤(h-l)^2*value a b c x := by rw [e];linarith
  exact nonneg_of_mul_nonneg_right product (pow_pos (sub_pos.mpr lt) 2)

private theorem nonneg {a b c l h : ℚ} {x : ℝ} (ok : valid a b c l h=true)
    (xl : (l:ℝ)≤x) (xh : x≤(h:ℝ)) : 0≤value (a:ℝ) (b:ℝ) (c:ℝ) x := by
  obtain ⟨v0,v1,v2⟩ := of_decide_eq_true ok
  apply middle xl xh
  · dsimp [value] at v0 ⊢;exact_mod_cast v0
  · exact_mod_cast v1
  · dsimp [value] at v2 ⊢;exact_mod_cast v2

def leaf (A B E C V K l h : ℚ) : Bool :=
  decide (0≤B ∧ 0≤K ∧ 0≤A+B*l) &&
    (valid (K*B^2) (2*K*A*B-1/E) (K*A^2+V) l h ||
     valid (K*B^2-C/E^2) (2*K*A*B) (K*A^2) l h)

def check (A B E C V K : ℚ) : ℕ → ℚ → ℚ → Bool
  | 0,l,h => leaf A B E C V K l h
  | d+1,l,h => leaf A B E C V K l h ||
    (check A B E C V K d l ((l+h)/2) && check A B E C V K d ((l+h)/2) h)

private theorem priced {A B E C V K l h : ℚ} {x w s : ℝ}
    (ok : leaf A B E C V K l h=true) (xl : (l:ℝ)≤x) (xh : x≤(h:ℝ))
    (lin : w≤x/E-V) (quad : w≤C*(x/E)^2) (low : (A:ℝ)+B*x≤s) : w≤K*s^2 := by
  simp only [leaf,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ok
  obtain ⟨⟨b,k,first⟩,can⟩ := ok
  have bn : 0≤(B:ℝ) := by exact_mod_cast b
  have kn : 0≤(K:ℝ) := by exact_mod_cast k
  have p0 : 0≤(A:ℝ)+B*l := by exact_mod_cast first
  have pl : 0≤(A:ℝ)+B*x := p0.trans (add_le_add_right (mul_le_mul_of_nonneg_left xl bn) _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pl low 2) kn)
  rcases can with v|v
  · have h:=nonneg v xl xh
    unfold value at h
    push_cast at h
    calc w ≤ x/E-V := lin
         _ ≤ K*(A+B*x)^2 := by
           simp only [div_eq_mul_inv] at h ⊢
           linear_combination h
  · have h:=nonneg v xl xh
    unfold value at h
    push_cast at h
    calc w ≤ C*(x/E)^2 := quad
         _ ≤ K*(A+B*x)^2 := by
           simp only [div_eq_mul_inv, inv_pow] at h ⊢
           linear_combination h

theorem sound {A B E C V K l h : ℚ} {x w s : ℝ} (d : ℕ)
    (ok : check A B E C V K d l h=true) (xl : (l:ℝ)≤x) (xh : x≤(h:ℝ))
    (lin : w≤x/E-V) (quad : w≤C*(x/E)^2) (low : (A:ℝ)+B*x≤s) : w≤K*s^2 := by
  induction d generalizing l h with
  | zero => exact priced ok xl xh lin quad low
  | succ d ih =>
    simp only [check,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with ok|⟨a,b⟩
    · exact priced ok xl xh lin quad low
    · by_cases mid : x≤(((l+h)/2:ℚ):ℝ)
      · exact ih a xl mid
      · exact ih b (le_of_not_ge mid) xh

#print axioms sound
end ClosedCusp.BernsteinPanels
