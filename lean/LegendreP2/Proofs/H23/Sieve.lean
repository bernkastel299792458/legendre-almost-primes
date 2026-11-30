import LegendreP2.Proofs.H23.SieveCore
import LegendreP2.Proofs.H23.PrimeTable
import LegendreP2.Proofs.G23.OddLattice

/-! S9 §4. Checkpoints of the capacity-indexed sieve. A certified vector at a
strict prime endpoint can be extended by a half-open block of actual primes.
The lookup applies to each divisor, including marked primes in the sift. -/

namespace LegendreP2.Proofs.H23
open LegendreP2.Skeleton LegendreP2.Proofs.G23

def SieveValid (top : ℕ) (v : Array SieveEntry) : Prop :=
  ∃ ps : List ℕ, (∀ p, p ∈ ps ↔ p < top ∧ p.Prime) ∧ SieveBounds ps v

theorem sieve_initial : SieveValid 0 sieveInit :=
  ⟨[], by simp, initial_bounds⟩

private theorem fold_bounds (xs ps : List ℕ) (v : Array SieveEntry)
    (hv : SieveBounds ps v) (hps : ∀ p ∈ ps, Nat.Prime p) (hxs : xs.Nodup)
    (hnew : ∀ p ∈ xs, p.Prime ∧ p ∉ ps) :
    SieveBounds (xs.reverse ++ ps) (xs.foldl sieveStep v) := by
  induction xs generalizing ps v with
  | nil => simpa using hv
  | cons p xs ih =>
    have hp := hnew p List.mem_cons_self
    have hcop : ∀ q ∈ ps, Nat.Coprime q p :=
      fun q hq => (Nat.coprime_primes (hps q hq) hp.1).mpr (fun e => hp.2 (e ▸ hq))
    simp only [List.reverse_cons, List.foldl_cons, List.append_assoc, List.singleton_append]
    apply ih (p::ps) (sieveStep v p) (step_bounds hv p hp.1 hcop)
    · intro q h
      rcases List.mem_cons.mp h with rfl | h
      · exact hp.1
      · exact hps _ h
    · exact (List.nodup_cons.mp hxs).2
    · intro q hq
      have h := hnew q (List.mem_cons_of_mem p hq)
      refine ⟨h.1, ?_⟩
      intro hx
      rcases List.mem_cons.mp hx with he | hx
      · exact (List.nodup_cons.mp hxs).1 (he ▸ hq)
      · exact h.2 hx

theorem sieve_advance {a b : ℕ} {v w : Array SieveEntry} (hv : SieveValid a v)
    (hab : a ≤ b) (hb : b ≤ 65536) (h : (primeList a b).foldl sieveStep v = w) :
    SieveValid b w := by
  obtain ⟨ps,hps,hv⟩ := hv
  subst w
  refine ⟨(primeList a b).reverse ++ ps, ?_, ?_⟩
  · intro p
    rw [List.mem_append, List.mem_reverse, mem_primeList hb, hps]
    constructor
    · rintro (⟨_,hu,hp⟩ | ⟨hl,hp⟩)
      · exact ⟨hu,hp⟩
      · exact ⟨hl.trans_le hab,hp⟩
    · rintro ⟨hu,hp⟩
      rcases lt_or_ge p a with hl | hl
      · exact Or.inr ⟨hl,hp⟩
      · exact Or.inl ⟨hl,hu,hp⟩
  · apply fold_bounds _ ps v hv (fun p hp => ((hps p).mp hp).2) (nodup_primeList a b)
    intro p hp
    obtain ⟨hl,_,hpr⟩ := (mem_primeList hb).mp hp
    exact ⟨hpr, fun h => hl.not_gt ((hps p).mp h).1⟩

theorem sieve_lower {top : ℕ} {v : Array SieveEntry} (hv : SieveValid top v)
    (n d k : ℕ) (δ Z : ℝ) (hn : 0 < n) (hd : 0 < d) (hδ : 1/5 ≤ δ ∧ δ ≤ 1/2)
    (hk : k < 85) (hcap : (2:ℝ)^k * d ≤ ((1-δ)*(2*n))*32) (hZ : Z ≤ (top:ℝ)) :
    ((1-δ)*(2*n)/(d:ℝ)) * (((v[k]!).lo:ℝ)/1000000000000) ≤
      weightedTotal n δ (divisorTarget d Z) := by
  obtain ⟨ps,hps,hv⟩ := hv
  apply (bounds_lower hv n d k δ hn hd hδ hk hcap).trans
  exact divSiftMass_le_quotient n δ ps d Z (fun q hp hq =>
    (hps q).mpr ⟨Nat.cast_lt.mp (hq.trans_le hZ),hp⟩)

end LegendreP2.Proofs.H23
