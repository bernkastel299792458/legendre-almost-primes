import S8.SignedAuxTree

namespace ClosedCusp.BucketOracle
open LegendreP2.Skeleton LegendreP2.Proofs

structure Bound where
  radius : ℕ
  cut : ℕ
  floor : ℚ

def Sound (b : Bound) := (b.floor:ℝ) ≤ gram (gramSupport (b.radius:ℝ) b.cut)

def accepts (b : Bound) (s : SecondaryGram.Quote) (limit : ℕ) : Bool :=
  decide (2 ≤ s.radius ∧ s.cut ≤ limit ∧ 0 < s.floor ∧ s.radius=b.radius ∧ s.cut=b.cut ∧ s.floor ≤ b.floor)

def test (bs : List Bound) (s : SecondaryGram.Quote) (limit k : ℕ) : Bool :=
  bs.any (fun b => accepts b s limit) || S8SmallGram.check s limit k

theorem proves {bs : List Bound} (bank : ∀ b ∈ bs, Sound b) (pe : LegendreInputs.PrimeEstimates) :
    SignedRangeCell.Proves (test bs) := by
  intro s limit k ok
  simp only [test, Bool.or_eq_true] at ok
  rcases ok with found | basic
  · obtain ⟨b,mem,ok⟩ := List.any_eq_true.mp found
    obtain ⟨two,cap,pos,r,c,price⟩ := of_decide_eq_true ok
    refine ⟨two,cap,pos,?_⟩
    rw [r,c]
    exact ((Rat.cast_le (K:=ℝ)).mpr price).trans (bank b mem)
  · exact S8SmallGram.sound pe basic

#print axioms proves
end ClosedCusp.BucketOracle
