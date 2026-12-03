import LegendreP2.Proofs.H27a.BadChecker

/-! S8 §3. Verify each bad-square receipt on its entire closed row. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton LegendreP2.Proofs.G27
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

-- M00-B on [130,135].
#time theorem bad00 : MiddleBad ⟨0, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨0, by decide⟩) (middleReceipt ⟨0, by decide⟩)
    (64877/1000) (2087/500) (by decide +kernel)
#print axioms bad00

-- M01-B on [135,140].
#time theorem bad01 : MiddleBad ⟨1, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨1, by decide⟩) (middleReceipt ⟨1, by decide⟩)
    (41517/500) (4421/1000) (by decide +kernel)
#print axioms bad01

-- M02-B on [140,145].
#time theorem bad02 : MiddleBad ⟨2, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨2, by decide⟩) (middleReceipt ⟨2, by decide⟩)
    (20933/200) (1163/250) (by decide +kernel)
#print axioms bad02

-- M03-B on [145,149].
#time theorem bad03 : MiddleBad ⟨3, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨3, by decide⟩) (middleReceipt ⟨3, by decide⟩)
    (26087/200) (609/125) (by decide +kernel)
#print axioms bad03

-- M04-B on [149,154].
#time theorem bad04 : MiddleBad ⟨4, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨4, by decide⟩) (middleReceipt ⟨4, by decide⟩)
    (122399/1000) (4809/1000) (by decide +kernel)
#print axioms bad04

-- M05-B on [154,158].
#time theorem bad05 : MiddleBad ⟨5, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨5, by decide⟩) (middleReceipt ⟨5, by decide⟩)
    (150401/1000) (1003/200) (by decide +kernel)
#print axioms bad05

-- M06-B on [158,160].
#time theorem bad06 : MiddleBad ⟨6, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨6, by decide⟩) (middleReceipt ⟨6, by decide⟩)
    (176463/1000) (207/40) (by decide +kernel)
#print axioms bad06

-- M07-B on [160,161].
#time theorem bad07 : MiddleBad ⟨7, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨7, by decide⟩) (middleReceipt ⟨7, by decide⟩)
    (204983/1000) (1331/250) (by decide +kernel)
#print axioms bad07
end LegendreP2.Proofs.H27a
