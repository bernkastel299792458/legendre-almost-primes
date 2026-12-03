import SmallRadiusGram
import S9High.SecondaryGram

namespace LegendreP2.Proofs.S8SmallGram
open LegendreP2.Skeleton LegendreP2.Interval K3 SecondaryGram
set_option maxHeartbeats 0
set_option maxRecDepth 180000

/-- The same secondary-quote fields can use the original test, a continuous floor,
or a restricted finite walk through the first (k) verified primes. -/
def check (s : Quote) (limit k : ℕ) : Bool :=
  s.check limit || decide (2 ≤ s.cut ∧ s.cut ≤ s.radius ∧ s.cut ≤ limit ∧ 0 < s.floor ∧
      ((s.cut=s.radius ∧ (expPoint 16 s.logLo).hi ≤ (s.radius:ℚ) ∧ s.floor ≤ s.logLo+bonus s.radius) ∨
        ((Primes.P.take k).all (fun p=>decide (p < s.cut)) =true ∧
        s.floor*(10^9:ℕ) ≤ walk s.radius (10^9) (Primes.P.take k) 1 1)))

theorem sound {s : Quote} {limit k : ℕ} (pe : LegendreInputs.PrimeEstimates) (ok : check s limit k=true) :
    2 ≤ s.radius ∧ s.cut ≤ limit ∧ 0 < s.floor ∧ (s.floor:ℝ) ≤ gram (gramSupport (s.radius:ℝ) s.cut) := by
  simp only [check,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with known | ⟨two,cr,top,gp,branch⟩
  · exact s.sound pe known
  · refine ⟨two.trans cr,top,gp,?_⟩
    rcases branch with ⟨same,logTest,fee⟩ | ⟨cut,fee⟩
    · have l := (expPoint_sound 16 s.logLo).2.trans ((Rat.cast_le (K:=ℝ)).mpr logTest)
      have ll : (s.logLo:ℝ) ≤ Real.log (s.radius:ℝ) := by simpa using Real.log_le_log (Real.exp_pos _) l
      rw [same]
      have bound := (add_le_add ll le_rfl).trans (radius_bonus s.radius (by omega))
      exact (by exact_mod_cast fee : (s.floor:ℝ) ≤ (s.logLo:ℝ)+(bonus s.radius:ℝ)).trans bound
    · apply restrictedWalk s.radius s.cut (10^9) (Primes.P.take k)
        (fun p hp=>Primes.P_prime p (List.mem_of_mem_take hp))
        (Primes.P_sorted.sublist (List.take_sublist _ _)) _ (by omega) (by decide) s.floor fee
      intro p hp
      exact of_decide_eq_true (List.all_eq_true.mp cut p hp)

#print axioms sound
end LegendreP2.Proofs.S8SmallGram
