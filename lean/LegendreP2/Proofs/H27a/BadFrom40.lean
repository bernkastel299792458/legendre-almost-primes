import LegendreP2.Proofs.H27a.BadChecker

/-! S8 §3. Verify each bad-square receipt on its entire closed row. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton LegendreP2.Proofs.G27
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

-- M40-B on [237,240].
#time theorem bad40 : MiddleBad ⟨40, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨40, by decide⟩) (middleReceipt ⟨40, by decide⟩)
    (2051573/1000) (1907/250) (by decide +kernel)
#print axioms bad40

-- M41-B on [240,244].
#time theorem bad41 : MiddleBad ⟨41, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨41, by decide⟩) (middleReceipt ⟨41, by decide⟩)
    (2262961/1000) (3863/500) (by decide +kernel)
#print axioms bad41

-- M42-B on [244,247].
#time theorem bad42 : MiddleBad ⟨42, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨42, by decide⟩) (middleReceipt ⟨42, by decide⟩)
    (103143/40) (982/125) (by decide +kernel)
#print axioms bad42

-- M43-B on [247,250].
#time theorem bad43 : MiddleBad ⟨43, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨43, by decide⟩) (middleReceipt ⟨43, by decide⟩)
    (2843481/1000) (3977/500) (by decide +kernel)
#print axioms bad43

-- M44-B on [250,254].
#time theorem bad44 : MiddleBad ⟨44, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨44, by decide⟩) (middleReceipt ⟨44, by decide⟩)
    (3135289/1000) (2013/250) (by decide +kernel)
#print axioms bad44

-- M45-B on [254,258].
#time theorem bad45 : MiddleBad ⟨45, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨45, by decide⟩) (middleReceipt ⟨45, by decide⟩)
    (1785487/500) (4091/500) (by decide +kernel)
#print axioms bad45

-- M46-B on [258,265].
#time theorem bad46 : MiddleBad ⟨46, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨46, by decide⟩) (middleReceipt ⟨46, by decide⟩)
    (4066629/1000) (1039/125) (by decide +kernel)
#print axioms bad46

-- M47-B on [265,268].
#time theorem bad47 : MiddleBad ⟨47, by decide⟩ :=
  H27a.badCheck_sound (middleRow ⟨47, by decide⟩) (middleReceipt ⟨47, by decide⟩)
    (10195091/1000) (9231/1000) (by decide +kernel)
#print axioms bad47
end LegendreP2.Proofs.H27a
