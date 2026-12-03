import Mathlib.Tactic

namespace ClosedCusp.ZeroBernstein

def lin (A B E V K x y : ℚ) := K*(A+B*x)*(A+B*y)-(x+y)/(2*E)+V
def quad (A B E C K x y : ℚ) := K*(A+B*x)*(A+B*y)-C*(x/E)*(y/E)

def leaf (A B E C V K l h : ℚ) : Bool := decide (0<E ∧ 0≤K ∧ 0≤B ∧ 0≤A+B*l ∧
  ((0≤lin A B E V K l l ∧ 0≤lin A B E V K l h ∧ 0≤lin A B E V K h h) ∨
   (0≤quad A B E C K l l ∧ 0≤quad A B E C K l h ∧ 0≤quad A B E C K h h)))

def check (A B E C V K : ℚ) : ℕ → ℚ → ℚ → Bool
  | 0,l,h => leaf A B E C V K l h
  | d+1,l,h => leaf A B E C V K l h ||
    (check A B E C V K d l ((l+h)/2) && check A B E C V K d ((l+h)/2) h)

/-- The three Bernstein coefficients of a symmetric polynomial of bidegree one. -/
private theorem positive (a b c l x h : ℝ) (lx : l≤x) (xh : x≤h)
    (ll : 0 ≤ a+b*(l+l)+c*l*l) (lh : 0 ≤ a+b*(l+h)+c*l*h) (hh : 0 ≤ a+b*(h+h)+c*h*h) :
    0 ≤ a+b*(x+x)+c*x*x := by
  by_cases eq : l=h
  · have ex : x=l := le_antisymm (xh.trans_eq eq.symm) lx
    simpa only [ex] using ll
  have dh : 0<(h-l)^2 := sq_pos_of_pos (sub_pos.mpr (lt_of_le_of_ne (lx.trans xh) eq))
  apply nonneg_of_mul_nonneg_left (b:= (h-l)^2) _ dh
  calc
    0 ≤ (a+b*(l+l)+c*l*l)*(h-x)^2 + 2*(a+b*(l+h)+c*l*h)*(h-x)*(x-l) +
        (a+b*(h+h)+c*h*h)*(x-l)^2 := by
      have x1 := sub_nonneg.mpr lx
      have x2 := sub_nonneg.mpr xh
      positivity
    _ = (a+b*(x+x)+c*x*x)*(h-l)^2 := by ring

private theorem one {A B E C V K l h : ℚ} {x w s : ℝ}
    (ok : leaf A B E C V K l h=true) (xl : (l:ℝ)≤x) (xh : x≤(h:ℝ))
    (p : w ≤ x/E-V) (q : w ≤ C*(x/E)^2) (low : (A:ℝ)+B*x ≤ s) : w ≤ K*s^2 := by
  obtain ⟨E0,K0,B0,L0,cases⟩ := of_decide_eq_true ok
  have ep : 0<(E:ℝ) := by exact_mod_cast E0
  have bp : 0≤(B:ℝ) := Rat.cast_nonneg.mpr B0
  have kp : 0≤(K:ℝ) := Rat.cast_nonneg.mpr K0
  have t0 : 0≤(A:ℝ)+B*l := by exact_mod_cast L0
  have z : 0≤(A:ℝ)+B*x := t0.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left xl bp))
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z low 2) kp)
  rcases cases with ⟨ll,lh,hh⟩ | ⟨ll,lh,hh⟩
  · apply p.trans
    have aux (i j : ℚ) (v : 0≤lin A B E V K i j) :
        0≤((K:ℝ)*A^2+V)+((K:ℝ)*A*B-1/(2*E))*(i+j)+((K:ℝ)*B^2)*i*j := by
      have t := (Rat.cast_nonneg (K:=ℝ)).mpr v
      unfold lin at t;push_cast at t
      convert t using 1 <;> field_simp <;> ring
    have t := positive _ _ _ _ _ _ xl xh (aux _ _ ll) (aux _ _ lh) (aux _ _ hh)
    field_simp at t ⊢ <;> nlinarith only [t]
  · apply q.trans
    have aux (i j : ℚ) (v : 0≤quad A B E C K i j) :
        0≤(K:ℝ)*A^2+((K:ℝ)*A*B)*(i+j)+((K:ℝ)*B^2-C/E^2)*i*j := by
      have t := (Rat.cast_nonneg (K:=ℝ)).mpr v
      unfold quad at t;push_cast at t
      convert t using 1 <;> field_simp <;> ring
    have t := positive _ _ _ _ _ _ xl xh (aux _ _ ll) (aux _ _ lh) (aux _ _ hh)
    field_simp at t ⊢ <;> nlinarith only [t]

theorem sound {A B E C V K l h : ℚ} {x w s : ℝ} (d : ℕ)
    (ok : check A B E C V K d l h=true) (xl : (l:ℝ)≤x) (xh : x≤(h:ℝ))
    (p : w ≤ x/E-V) (q : w ≤ C*(x/E)^2) (low : (A:ℝ)+B*x ≤ s) : w ≤ K*s^2 := by
  induction d generalizing l h with
  | zero => exact one ok xl xh p q low
  | succ d ih =>
    simp only [check,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with ok | ⟨left,right⟩
    · exact one ok xl xh p q low
    · by_cases mid : x≤(((l+h)/2:ℚ):ℝ)
      · exact ih left xl mid
      · exact ih right (le_of_not_ge mid) xh

#print axioms sound
end ClosedCusp.ZeroBernstein
