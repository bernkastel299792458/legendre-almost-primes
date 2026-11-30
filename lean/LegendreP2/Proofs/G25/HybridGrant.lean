import LegendreP2.Proofs.G25.AllBad
import LegendreP2.Proofs.G25.ColumnJobs

/-! S9 §2, L7. The 30-wheel pays the seven bad-square caps on the
original windows. Only the two Rosser lower columns per row remain. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton

theorem hybridLowGrant
    (parts : type_of% positiveParts) (residue : type_of% residue_mass)
    (table : type_of% lowTableChecks) (split : type_of% squareSplit_sound)
    (wheel : type_of% wheelCap_sound) (geom : type_of% band_geometry)
    (degree : type_of% degreeOK_of_test)
    (root : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → ColumnJob i .root)
    (marked : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → ColumnJob i .marked)
    (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (smooth : type_of% lattice_smooth) (s : LowRow) (hs : s ∈ lowRows)
    (hf : s.method = .hybrid) (n : ℕ) (hn : 1 ≤ n) (hc : s.band.Contains (logX n)) :
    s.band.unitMass n * s.band.grant ≤
      positiveTotal n s.band.delta (s.band.kernel n) - badTotal n s.band.delta (s.band.kernel n) :=
  hybridLowGrant_of_badJobs parts residue root marked (hybridBad_all table split wheel geom degree)
    pe rs smooth s hs hf n hn hc

example (parts : type_of% positiveParts) (residue : type_of% residue_mass)
    (table : type_of% lowTableChecks) (split : type_of% squareSplit_sound)
    (wheel : type_of% wheelCap_sound) (geom : type_of% band_geometry)
    (degree : type_of% degreeOK_of_test)
    (root : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → ColumnJob i .root)
    (marked : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → ColumnJob i .marked) :
    type_of% LegendreP2.Skeleton.hybridLowGrant :=
  hybridLowGrant parts residue table split wheel geom degree root marked

end LegendreP2.Proofs.G25
