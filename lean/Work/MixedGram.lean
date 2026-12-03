import LegendreP2.Proofs.G12.OptimalSquare

namespace LegendreP2.Proofs.S8Mixed
open LegendreP2.Skeleton Finset
open private gramForm_perturb from LegendreP2.Proofs.G12.OptimalSquare

noncomputable def supported (T : Finset ℕ) (f : ℕ → ℝ) (d : ℕ) : ℝ := if d∈T then f d else 0
noncomputable def blend (S T : Finset ℕ) (α : ℝ) (d : ℕ) : ℝ :=
  (1-α)*selbergCoeff S d+α*supported T (selbergCoeff T) d

theorem extended (S T : Finset ℕ) (sub : T⊆S) (f : ℕ → ℝ) :
    gramForm S (supported T f) (supported T f) = gramForm T f f := by
  classical
  unfold gramForm
  rw [← Finset.sum_subset sub (f:=fun d => ∑ e∈S, supported T f d*supported T f e/(d.lcm e:ℕ)) (by
    intro d _ h; simp [supported,h])]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.sum_subset sub (f:=fun e => supported T f d*supported T f e/(d.lcm e:ℕ)) (by
    intro e _ h; simp [supported,h])]
  apply Finset.sum_congr rfl
  intro e he
  simp [supported,hd,he]

/-- The main term of a nested Selberg mixture loses quadratically in the mixing share. -/
theorem main (S T : Finset ℕ) (hS : divClosed S) (hT : divClosed T) (sub : T⊆S) (α : ℝ) :
    gramForm S (blend S T α) (blend S T α) = (1-α^2)/gram S + α^2/gram T := by
  let w := selbergCoeff S
  let g := supported T (selbergCoeff T)
  let f := fun d => g d-w d
  obtain ⟨one,_,base,orth⟩ := G12.optimal_square S hS
  obtain ⟨ot,_,small,_⟩ := G12.optimal_square T hT
  have z : f 1=0 := by simp [f,g,w,supported,hT.1,ot,one]
  have dot : gramForm S w f=0 := orth f z
  have add : (fun d => w d+(1:ℝ)*f d)=g := by funext d;simp [f]
  have p := gramForm_perturb S w f 1
  rw [add,dot] at p
  have gm : gramForm S g g=1/gram T := (extended S T sub _).trans small
  have big : gramForm S w w=1/gram S := base
  have gap : gramForm S f f=1/gram T-1/gram S := by rw [gm,big] at p;linarith
  have shape : blend S T α=(fun d=>w d+α*f d) := by funext d;dsimp [blend,w,f,g];ring
  rw [shape,gramForm_perturb,dot,big,gap]
  ring

theorem singleton (S T : Finset ℕ) (p : ℕ) (α : ℝ) :
    1+blend S T α p = (1-α)*(1+selbergCoeff S p)+α*(1+supported T (selbergCoeff T) p) := by
  unfold blend;ring

#print axioms main
#print axioms singleton
end LegendreP2.Proofs.S8Mixed
