import LegendreP2.Proofs.H27a.SmallKnotData00
import LegendreP2.Proofs.H27a.SmallKnotData01
import LegendreP2.Proofs.H27a.SmallKnotData02
import LegendreP2.Proofs.H27a.SmallKnotData03
import LegendreP2.Proofs.H27a.SmallKnotData04
import LegendreP2.Proofs.H27a.SmallKnotData05
import LegendreP2.Proofs.H27a.SmallKnotData06
import LegendreP2.Proofs.G27.BadCheck

/-! S8 marked Abel knots. Outward finite-prefix enclosures on a closed range. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Primes
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def smallKnots : KnotTree := (.split ⟨2796,11,2,79359450,20714022,2629812610898699⟩ (.split ⟨602,9,2,64002573,18563380,2391081459234134⟩ knotPart00 (.split ⟨1204,10,2,70934045,19591652,2504672318611533⟩ knotPart01 knotPart02)) (.split ⟨18930,14,3,98485031,22873192,2870358873828710⟩ (.split ⟨7133,12,3,88724870,21829549,2753947708290679⟩ knotPart03 knotPart04) (.split ⟨50967,15,3,108389335,23831444,2977931901766386⟩ knotPart05 knotPart06)))
private theorem sound : smallKnots.Sound ⟨90,6,2,44998095,15040349,2018184503180732⟩ ⟨65536,16,3,110903547,24060756,3003702763599002⟩ := (KnotTree.combine (KnotTree.combine knotPart00Ok (KnotTree.combine knotPart01Ok knotPart02Ok)) (KnotTree.combine (KnotTree.combine knotPart03Ok knotPart04Ok) (KnotTree.combine knotPart05Ok knotPart06Ok)))
private theorem initial : GridPoint.State ⟨90,6,2,44998095,15040349,2018184503180732⟩ := by
  refine ⟨?_, GridPoint.logsOK_sound (by decide +kernel), by decide⟩
  change fixedBlock gridScale 1510 bridgeMask 0 90 = _
  refine (bridgeSum_eq _ _ _ (by decide)).symm.trans ?_
  decide +kernel
def smallKnotLo := knotLower smallKnots
def smallKnotHi := knotUpper smallKnots
theorem smallKnotBound (a b : ℕ) (x : ℝ) (hl : 90 ≤ x) (hr : x ≤ 65536)
    (ha : (a:ℝ) ≤ x) (hb : x ≤ (b:ℝ)) :
    (smallKnotLo a b:ℝ) ≤ LegendreInputs.Hleft x - LegendreInputs.center x ∧
    LegendreInputs.Hleft x - LegendreInputs.center x ≤ (smallKnotHi a b:ℝ) :=
  (sound initial).2.1 a b x (by simpa using hl) (by simpa using hr) ha hb
def smallLogLo := knotLogLower smallKnots
def smallLogHi := knotLogUpper smallKnots
theorem smallLogBound (tlo thi : ℚ) (ht : 9/2 ≤ tlo) (hu : thi ≤ 11)
    (x : ℝ) (hx : 0 < x) (hl : (tlo:ℝ) ≤ Real.log x) (hr : Real.log x ≤ (thi:ℝ)) :
    (smallLogLo tlo thi:ℝ) ≤ LegendreInputs.Hleft x - LegendreInputs.center x ∧
    LegendreInputs.Hleft x - LegendreInputs.center x ≤ (smallLogHi tlo thi:ℝ) := by
  have hlower : (90:ℝ) ≤ Real.exp (9/2) := by
    have h : (90:ℚ) ≤ G27.badExpLower (9/2) := by decide +kernel
    simpa using ((Rat.cast_le (K:=ℝ)).mpr h).trans (G27.badExpLower_sound (9/2))
  have hupper : Real.exp 11 ≤ (65536:ℝ) := by
    have h : (Interval.expPoint 16 11).hi ≤ 65536 := by decide +kernel
    exact_mod_cast (Interval.expPoint_sound 16 11).2.trans (Rat.cast_le.mpr h)
  have ht' : (9/2:ℝ) ≤ (tlo:ℝ) := by simpa using ((Rat.cast_le (K:=ℝ)).mpr ht)
  have hu' : (thi:ℝ) ≤ 11 := by exact_mod_cast hu
  have low := hlower.trans ((Real.exp_le_exp.mpr (ht'.trans hl)).trans_eq (Real.exp_log hx))
  have high := ((Real.log_le_iff_le_exp hx).mp (hr.trans hu')).trans hupper
  exact (sound initial).2.2 tlo thi x (by simpa using low) (by simpa using high) hl hr
end LegendreP2.Proofs.H27a
