import LegendreP2.Proofs.H27a.BadChecker

/-! S8 §3. Verify each bad-square receipt on its entire closed row. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton LegendreP2.Proofs.G27
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

-- M08-B on [161,163].
#time theorem bad08 : MiddleBad ⟨8, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨8, by decide⟩) (middleReceipt ⟨8, by decide⟩)
    (198453/1000) (1323/250) (by decide +kernel)
#print axioms bad08

-- M09-B on [163,165].
#time theorem bad09 : MiddleBad ⟨9, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨9, by decide⟩) (middleReceipt ⟨9, by decide⟩)
    (107199/500) (5369/1000) (by decide +kernel)
#print axioms bad09

-- M10-B on [165,171].
#time theorem bad10 : MiddleBad ⟨10, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨10, by decide⟩) (middleReceipt ⟨10, by decide⟩)
    (231457/1000) (2723/500) (by decide +kernel)
#print axioms bad10

-- M11-B on [171,175].
#time theorem bad11 : MiddleBad ⟨11, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨11, by decide⟩) (middleReceipt ⟨11, by decide⟩)
    (58023/200) (709/125) (by decide +kernel)
#print axioms bad11

-- M12-B on [175,177].
#time theorem bad12 : MiddleBad ⟨12, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨12, by decide⟩) (middleReceipt ⟨12, by decide⟩)
    (87959/200) (761/125) (by decide +kernel)
#print axioms bad12

-- M13-B on [177,180].
#time theorem bad13 : MiddleBad ⟨13, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨13, by decide⟩) (middleReceipt ⟨13, by decide⟩)
    (270809/1000) (5603/1000) (by decide +kernel)
#print axioms bad13

-- M14-B on [180,184].
#time theorem bad14 : MiddleBad ⟨14, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨14, by decide⟩) (middleReceipt ⟨14, by decide⟩)
    (44581/200) (676/125) (by decide +kernel)
#print axioms bad14

-- M15-B on [184,187].
#time theorem bad15 : MiddleBad ⟨15, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨15, by decide⟩) (middleReceipt ⟨15, by decide⟩)
    (127997/500) (5547/1000) (by decide +kernel)
#print axioms bad15
end LegendreP2.Proofs.H27a
