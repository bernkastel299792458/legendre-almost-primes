import LegendreP2.Proofs.H27a.BadChecker

/-! S8 §3. Verify each bad-square receipt on its entire closed row. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton LegendreP2.Proofs.G27
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

-- M24-B on [204,207].
#time theorem bad24 : MiddleBad ⟨24, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨24, by decide⟩) (middleReceipt ⟨24, by decide⟩)
    (1327553/1000) (7193/1000) (by decide +kernel)
#print axioms bad24

-- M25-B on [207,210].
#time theorem bad25 : MiddleBad ⟨25, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨25, by decide⟩) (middleReceipt ⟨25, by decide⟩)
    (739739/500) (7301/1000) (by decide +kernel)
#print axioms bad25

-- M26-B on [210,212].
#time theorem bad26 : MiddleBad ⟨26, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨26, by decide⟩) (middleReceipt ⟨26, by decide⟩)
    (329681/200) (7409/1000) (by decide +kernel)
#print axioms bad26

-- M27-B on [212,214].
#time theorem bad27 : MiddleBad ⟨27, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨27, by decide⟩) (middleReceipt ⟨27, by decide⟩)
    (8857/5) (7481/1000) (by decide +kernel)
#print axioms bad27

-- M28-B on [214,216].
#time theorem bad28 : MiddleBad ⟨28, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨28, by decide⟩) (middleReceipt ⟨28, by decide⟩)
    (1903407/1000) (7553/1000) (by decide +kernel)
#print axioms bad28

-- M29-B on [216,218].
#time theorem bad29 : MiddleBad ⟨29, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨29, by decide⟩) (middleReceipt ⟨29, by decide⟩)
    (2045089/1000) (61/8) (by decide +kernel)
#print axioms bad29

-- M30-B on [218,220].
#time theorem bad30 : MiddleBad ⟨30, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨30, by decide⟩) (middleReceipt ⟨30, by decide⟩)
    (2197153/1000) (962/125) (by decide +kernel)
#print axioms bad30

-- M31-B on [220,222].
#time theorem bad31 : MiddleBad ⟨31, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨31, by decide⟩) (middleReceipt ⟨31, by decide⟩)
    (59009/25) (971/125) (by decide +kernel)
#print axioms bad31
end LegendreP2.Proofs.H27a
