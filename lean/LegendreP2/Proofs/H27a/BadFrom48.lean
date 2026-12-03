import LegendreP2.Proofs.H27a.BadChecker

/-! S8 §3. Verify each bad-square receipt on its entire closed row. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton LegendreP2.Proofs.G27
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

-- M48-B on [268,272].
#time theorem bad48 : MiddleBad ⟨48, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨48, by decide⟩) (middleReceipt ⟨48, by decide⟩)
    (4280197/500) (1132/125) (by decide +kernel)
#print axioms bad48

-- M49-B on [272,279].
#time theorem bad49 : MiddleBad ⟨49, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨49, by decide⟩) (middleReceipt ⟨49, by decide⟩)
    (2450997/250) (1149/125) (by decide +kernel)
#print axioms bad49

-- M50-B on [279,290].
#time theorem bad50 : MiddleBad ⟨50, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨50, by decide⟩) (middleReceipt ⟨50, by decide⟩)
    (12429017/1000) (9429/1000) (by decide +kernel)
#print axioms bad50

-- M51-B on [290,306].
#time theorem bad51 : MiddleBad ⟨51, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨51, by decide⟩) (middleReceipt ⟨51, by decide⟩)
    (18039847/1000) (4901/500) (by decide +kernel)
#print axioms bad51

-- M52-B on [306,325].
#time theorem bad52 : MiddleBad ⟨52, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨52, by decide⟩) (middleReceipt ⟨52, by decide⟩)
    (31002799/1000) (10343/1000) (by decide +kernel)
#print axioms bad52
end LegendreP2.Proofs.H27a
