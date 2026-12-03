import LegendreP2.Proofs.G28.OddBoxPrice
import LegendreP2.Skeleton.Inputs

/-! S7, F-ROS. Density bounds on the right-closed odd Fourier axes.
The prime estimate in the input API counts left-closed, right-open boxes.
Enlarging the upper endpoint by an arbitrarily small amount transfers
the same rate, including when the original upper endpoint is prime. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreInputs Finset
noncomputable section

theorem rightClosedPrimeCount (h : halfBoxBound) (Q : Finset ℕ) (U s : ℝ)
    (hu : 0 < U) (hs : 23 ≤ s) (hl : s ≤ Real.log (U/2))
    (mem : ∀ q ∈ Q, q.Prime ∧ U/2 < q ∧ (q : ℝ) ≤ U) :
    (Q.card : ℝ) ≤ U * (1/(2*s) + (42/100)/s^3) := by
  let C := 1/(2*s) + (42/100)/s^3
  have sp : 0 < s := by linarith
  have cp : 0 < C := by dsimp [C]; positivity
  change (Q.card : ℝ) ≤ U*C
  by_cases ne : Q.Nonempty
  · by_contra! fail
    let q := Q.min' ne
    have left := (mem q (Q.min'_mem ne)).2.1
    have gap : U < min (2*(q:ℝ)) ((Q.card:ℝ)/C) :=
      lt_min (by linarith) ((lt_div_iff₀ cp).mpr fail)
    obtain ⟨V, hUV, hV⟩ := exists_between gap
    obtain ⟨hVq, hVC⟩ := lt_min_iff.mp hV
    let P := primesLT V
    let R := primesLT (V/2)
    have vp := hu.trans hUV
    have incl : R ⊆ P := by
      intro p hp
      obtain ⟨lt, prime⟩ := Nat.mem_primesBelow.mp hp
      exact Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr ((Nat.lt_ceil.mp lt).trans (by linarith)), prime⟩
    have sub : Q ⊆ P \ R := by
      intro p hp
      obtain ⟨prime, _, le⟩ := mem p hp
      have qle : (q:ℝ) ≤ p := by exact_mod_cast Q.min'_le p hp
      refine mem_sdiff.mpr ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr (le.trans_lt hUV), prime⟩, ?_⟩
      intro tooLow
      have below : (p:ℝ) < V/2 := Nat.lt_ceil.mp (Nat.mem_primesBelow.mp tooLow).1
      linarith
    have count := card_le_card sub
    rw [card_sdiff_of_subset incl] at count
    have count' : (Q.card:ℝ) ≤ ((P.card - R.card : ℕ):ℝ) := by exact_mod_cast count
    rw [Nat.cast_sub (card_le_card incl)] at count'
    have tier := hl.trans (Real.log_le_log (by positivity) (by linarith : U/2 ≤ V/2))
    exact ((lt_div_iff₀ cp).mp hVC).not_ge (count'.trans (h V s hs tier vp))
  · rw [not_nonempty_iff_eq_empty.mp ne, card_empty, Nat.cast_zero]
    exact mul_nonneg hu.le cp.le

theorem oddAxisCount (U : ℝ) (hu : 128 ≤ U) :
    ((oddAxis U).card : ℝ) ≤ (33/128)*U := by
  let a : ℤ := ⌊(U/2-1)/2⌋
  let b : ℤ := ⌊(U-1)/2⌋
  have ab : a ≤ b := Int.floor_mono (by linarith)
  have rep (q : ℕ) (hq : q ∈ oddAxis U) : q = 2*(q/2)+1 := by
    obtain ⟨k, hk⟩ := (mem_filter.mp hq).2
    omega
  have count := card_le_card_of_injOn (s := oddAxis U) (t := Ioc a b)
    (fun q : ℕ => ((q/2:ℕ):ℤ)) (by
      intro q hq
      have hh := mem_Ioc.mp (mem_filter.mp hq).1
      have lo := (Nat.floor_lt (by linarith : 0 ≤ U/2)).mp hh.1
      have hi := (Nat.le_floor_iff (by linarith : 0 ≤ U)).mp hh.2
      have eq : (q:ℝ) = 2*((q/2:ℕ):ℝ)+1 := by exact_mod_cast rep q hq
      apply mem_Ioc.mpr
      constructor
      · apply Int.floor_lt.mpr
        simp only [Int.cast_natCast]
        linarith
      · apply Int.le_floor.mpr
        simp only [Int.cast_natCast]
        linarith) (by
      intro q hq p hp eq
      have hq' := rep q hq
      have hp' := rep p hp
      dsimp at eq
      omega)
  rw [Int.card_Ioc] at count
  have count' : ((oddAxis U).card:ℤ) ≤ b-a := by omega
  have countR : ((oddAxis U).card:ℝ) ≤ (b:ℝ)-(a:ℝ) := by exact_mod_cast count'
  have lo := Int.lt_floor_add_one ((U/2-1)/2)
  have hi := Int.floor_le ((U-1)/2)
  dsimp [a,b] at countR
  linarith

#print axioms rightClosedPrimeCount
#print axioms oddAxisCount
end
end LegendreP2.Proofs.H28
