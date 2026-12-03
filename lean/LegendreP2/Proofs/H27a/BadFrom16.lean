import LegendreP2.Proofs.H27a.BadChecker

/-! S8 §3. Verify each bad-square receipt on its entire closed row. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton LegendreP2.Proofs.G27
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

-- M16-B on [187,190].
#time theorem bad16 : MiddleBad ⟨16, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨16, by decide⟩) (middleReceipt ⟨16, by decide⟩)
    (141811/500) (5649/1000) (by decide +kernel)
#print axioms bad16

-- M17-B on [189,192].
#time theorem bad17 : MiddleBad ⟨17, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨17, by decide⟩) (middleReceipt ⟨17, by decide⟩)
    (384371/500) (3323/500) (by decide +kernel)
#print axioms bad17

-- M18-B on [192,194].
#time theorem bad18 : MiddleBad ⟨18, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨18, by decide⟩) (middleReceipt ⟨18, by decide⟩)
    (85813/100) (1689/250) (by decide +kernel)
#print axioms bad18

-- M19-B on [194,198].
#time theorem bad19 : MiddleBad ⟨19, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨19, by decide⟩) (middleReceipt ⟨19, by decide⟩)
    (923213/1000) (6829/1000) (by decide +kernel)
#print axioms bad19

-- M20-B on [198,199].
#time theorem bad20 : MiddleBad ⟨20, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨20, by decide⟩) (middleReceipt ⟨20, by decide⟩)
    (267009/250) (279/40) (by decide +kernel)
#print axioms bad20

-- M21-B on [199,200].
#time theorem bad21 : MiddleBad ⟨21, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨21, by decide⟩) (middleReceipt ⟨21, by decide⟩)
    (1107557/1000) (7011/1000) (by decide +kernel)
#print axioms bad21

-- M22-B on [200,203].
#time theorem bad22 : MiddleBad ⟨22, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨22, by decide⟩) (middleReceipt ⟨22, by decide⟩)
    (1148501/1000) (881/125) (by decide +kernel)
#print axioms bad22

-- M23-B on [200,204].
#time theorem bad23 : MiddleBad ⟨23, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨23, by decide⟩) (middleReceipt ⟨23, by decide⟩)
    (1148501/1000) (881/125) (by decide +kernel)
#print axioms bad23
end LegendreP2.Proofs.H27a
