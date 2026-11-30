import LegendreP2.Proofs.G24.WheelMask
import LegendreP2.Proofs.G24.WheelLP
import LegendreP2.Proofs.G24.WheelCap
import LegendreP2.Proofs.G24.SquareSplit
import LegendreP2.Proofs.G24.TagBadCap

/-! S8 FINITE8 and S9 PROOF §§5–6. Check the public interfaces and inspect
the axioms used by the proof terms for the five G24 leaves. -/
namespace LegendreP2.Proofs.G24

example : type_of% LegendreP2.Skeleton.wheelMask_bound := wheelMask_bound
example : type_of% LegendreP2.Skeleton.wheelLP_bound := wheelLP_bound
example : type_of% LegendreP2.Skeleton.wheelCap_sound := wheelCap_sound
example : type_of% LegendreP2.Skeleton.squareSplit_sound := squareSplit_sound
example : type_of% LegendreP2.Skeleton.allTagBadCap := allTagBadCap

example : LegendreP2.Skeleton.WheelAPI := ⟨wheelLP_bound wheelMask_bound⟩

example (s : LegendreP2.Skeleton.LowRow) (hs : s ∈ LegendreP2.Skeleton.lowRows)
    (sm : Bool) (x y b : ℚ) (hf : s.method = .allTags sm x y b)
    (n : ℕ) (hn : 1 ≤ n) (hc : s.band.Contains (LegendreP2.Skeleton.logX n)) :
    LegendreP2.Skeleton.badTotal n s.band.delta (s.band.kernel n) ≤ s.band.unitMass n * b :=
  allTagBadCap squareSplit_sound s hs sm x y b hf n hn hc

#print axioms wheelMask_bound
#print axioms wheelLP_bound
#print axioms wheelCap_sound
#print axioms squareSplit_sound
#print axioms allTagBadCap

end LegendreP2.Proofs.G24
