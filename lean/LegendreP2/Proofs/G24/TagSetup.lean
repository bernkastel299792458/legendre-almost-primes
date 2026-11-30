import LegendreP2.Proofs.G24.SmallPlans
import LegendreP2.Proofs.G24.FiniteTagPlans

/-! S9 PROOF §§5–6. Check coverage, integer endpoints, the lower sieve
cutoff and the prime divisors of each fixed low-row wheel. -/

namespace LegendreP2.Proofs.G24
open LegendreP2.Skeleton

def TagCell.Band (c : TagCell) (r : BandRow) : BandRow :=
  {r with lo := c.lo, hi := some c.hi}

def TagCell.setup (c : TagCell) (r : BandRow) : Bool :=
  decide (c.Geometry r ∧ ∀ q ∈ c.M.primeFactors, q ≤ c.cut)

def tagRowPlans : List (LowRow × List TagCell) :=
  lowRows.zip (smallTagPlans ++ finiteTagPlans)

def tagCoverOK : Bool :=
  lowRows.all fun s => match s.method with
  | .hybrid => true
  | .allTags _ _ _ b => decide (0 ≤ b) && tagRowPlans.any fun ⟨t, cs⟩ =>
    decide (s = t) && chainCheck (cs.map (·.Band s.band)) s.band.lo s.band.hi

def tagSetupOK : Bool :=
  tagRowPlans.all fun ⟨s, cs⟩ => cs.all (·.setup s.band)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem tagCover_checked : tagCoverOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem tagSetup_checked : tagSetupOK = true := by decide +kernel

end LegendreP2.Proofs.G24
