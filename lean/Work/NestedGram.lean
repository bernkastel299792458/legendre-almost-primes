import MixedGram

namespace LegendreP2.Proofs.S8Mixed
open LegendreP2.Skeleton Finset
open private gramForm_perturb from LegendreP2.Proofs.G12.OptimalSquare
noncomputable section

def nested (S T : Finset ℕ) (α : ℝ) (f : ℕ → ℝ) (d : ℕ) : ℝ :=
  (1-α)*selbergCoeff S d + α*supported T f d

/-- An arbitrary normalized vector on the smaller support may replace its Selberg optimum.
    This admits any finite chain by repeated substitution. -/
theorem nested_main (S T : Finset ℕ) (s : divClosed S) (one : 1 ∈ T) (sub : T ⊆ S)
    (α : ℝ) (f : ℕ → ℝ) (normalized : f 1=1) :
    gramForm S (nested S T α f) (nested S T α f) =
      (1-α^2)/gram S + α^2*gramForm T f f := by
  let w := selbergCoeff S
  let g := supported T f
  let d := fun i => g i - w i
  obtain ⟨sw,_,main,ortho⟩ := G12.optimal_square S s
  have zero : d 1=0 := by simp [d,g,w,supported,one,normalized,sw]
  have eq1 : (fun i => w i+(1:ℝ)*d i)=g := by funext i; simp [d]
  have q := gramForm_perturb S w d 1
  rw [eq1,ortho d zero] at q
  have small : gramForm S g g = gramForm T f f := extended S T sub f
  have big : gramForm S w w = 1 / gram S := main
  have loss : gramForm S d d = gramForm T f f - 1/gram S := by
    rw [small,big] at q; linarith
  have form : nested S T α f = (fun i => w i + α*d i) := by
    funext i; dsimp [nested,w,d,g]; ring
  rw [form,gramForm_perturb,ortho d zero,big,loss]
  ring

theorem nested_one (S T : Finset ℕ) (s : divClosed S) (one : 1∈T) (α : ℝ)
    (f : ℕ → ℝ) (hf : f 1=1) : nested S T α f 1=1 := by
  have o := (G12.optimal_square S s).1
  simp [nested,supported,one,hf,o]

theorem three_main (S T U : Finset ℕ) (s : divClosed S) (t : divClosed T) (u : divClosed U)
    (st : T⊆S) (tu : U⊆T) (α β : ℝ) :
    gramForm S (nested S T α (blend T U β)) (nested S T α (blend T U β)) =
      (1-α^2)/gram S + α^2*(1-β^2)/gram T + (α*β)^2/gram U := by
  have norm : blend T U β 1 = 1 :=
    nested_one T U t u.1 β _ (G12.optimal_square U u).1
  rw [nested_main S T s t.1 st α _ norm,S8Mixed.main T U t u tu β]
  ring

#print axioms nested_main
#print axioms three_main
end
end LegendreP2.Proofs.S8Mixed
