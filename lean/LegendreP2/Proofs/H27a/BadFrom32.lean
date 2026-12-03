import LegendreP2.Proofs.H27a.BadChecker

/-! S8 §3. Verify each bad-square receipt on its entire closed row. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton LegendreP2.Proofs.G27
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

-- M32-B on [222,224].
#time theorem bad32 : MiddleBad ⟨32, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨32, by decide⟩) (middleReceipt ⟨32, by decide⟩)
    (316941/125) (196/25) (by decide +kernel)
#print axioms bad32

-- M33-B on [224,226].
#time theorem bad33 : MiddleBad ⟨33, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨33, by decide⟩) (middleReceipt ⟨33, by decide⟩)
    (2723531/1000) (7911/1000) (by decide +kernel)
#print axioms bad33

-- M34-B on [226,228].
#time theorem bad34 : MiddleBad ⟨34, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨34, by decide⟩) (middleReceipt ⟨34, by decide⟩)
    (365664/125) (7983/1000) (by decide +kernel)
#print axioms bad34

-- M35-B on [228,230].
#time theorem bad35 : MiddleBad ⟨35, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨35, by decide⟩) (middleReceipt ⟨35, by decide⟩)
    (3141879/1000) (4027/500) (by decide +kernel)
#print axioms bad35

-- M36-B on [230,232].
#time theorem bad36 : MiddleBad ⟨36, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨36, by decide⟩) (middleReceipt ⟨36, by decide⟩)
    (3374317/1000) (65/8) (by decide +kernel)
#print axioms bad36

-- M37-B on [232,234].
#time theorem bad37 : MiddleBad ⟨37, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨37, by decide⟩) (middleReceipt ⟨37, by decide⟩)
    (905947/250) (8197/1000) (by decide +kernel)
#print axioms bad37

-- M38-B on [234,236].
#time theorem bad38 : MiddleBad ⟨38, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨38, by decide⟩) (middleReceipt ⟨38, by decide⟩)
    (194577/50) (2067/250) (by decide +kernel)
#print axioms bad38

-- M39-B on [236,237].
#time theorem bad39 : MiddleBad ⟨39, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨39, by decide⟩) (middleReceipt ⟨39, by decide⟩)
    (992767/500) (1519/200) (by decide +kernel)
#print axioms bad39
end LegendreP2.Proofs.H27a
