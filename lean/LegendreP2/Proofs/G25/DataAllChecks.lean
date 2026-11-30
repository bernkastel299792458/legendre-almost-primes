import LegendreP2.Proofs.G25.DataPerRow

/-! S9 section 5. Assemble the 38 checked receipts. -/
namespace LegendreP2.Proofs.G25

theorem frozen_check (i : Fin 38) : (frozenReceipt i).check (frozenRow i).band = true := by
  fin_cases i
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact frozen_check19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31
  · exact frozen_check32
  · exact checked33
  · exact checked34
  · exact checked35
  · exact checked36
  · exact checked37
  · exact checked38

#print axioms frozen_check

end LegendreP2.Proofs.G25
