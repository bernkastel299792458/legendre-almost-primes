import LegendreP2.Proofs.G25.DataChecks

/-! S9 §5. Each finite row is checked independently. The final Fin 38
elimination reuses its row theorem; it never selects a receipt after n. -/
namespace LegendreP2.Proofs.G25

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem checked01 : (frozenReceipt 0).check (frozenRow 0).band = true := by
  decide +kernel

theorem checked02 : (frozenReceipt 1).check (frozenRow 1).band = true := by
  decide +kernel

theorem checked03 : (frozenReceipt 2).check (frozenRow 2).band = true := by
  decide +kernel

theorem checked04 : (frozenReceipt 3).check (frozenRow 3).band = true := by
  decide +kernel

theorem checked05 : (frozenReceipt 4).check (frozenRow 4).band = true := by
  decide +kernel

theorem checked06 : (frozenReceipt 5).check (frozenRow 5).band = true := by
  decide +kernel

theorem checked07 : (frozenReceipt 6).check (frozenRow 6).band = true := by
  decide +kernel

theorem checked08 : (frozenReceipt 7).check (frozenRow 7).band = true := by
  decide +kernel

theorem checked09 : (frozenReceipt 8).check (frozenRow 8).band = true := by
  decide +kernel

theorem checked10 : (frozenReceipt 9).check (frozenRow 9).band = true := by
  decide +kernel

theorem checked11 : (frozenReceipt 10).check (frozenRow 10).band = true := by
  decide +kernel

theorem checked12 : (frozenReceipt 11).check (frozenRow 11).band = true := by
  decide +kernel

theorem checked13 : (frozenReceipt 12).check (frozenRow 12).band = true := by
  decide +kernel

theorem checked14 : (frozenReceipt 13).check (frozenRow 13).band = true := by
  decide +kernel

theorem checked15 : (frozenReceipt 14).check (frozenRow 14).band = true := by
  decide +kernel

theorem checked16 : (frozenReceipt 15).check (frozenRow 15).band = true := by
  decide +kernel

theorem checked17 : (frozenReceipt 16).check (frozenRow 16).band = true := by
  decide +kernel

theorem checked18 : (frozenReceipt 17).check (frozenRow 17).band = true := by
  decide +kernel

theorem checked20 : (frozenReceipt 19).check (frozenRow 19).band = true := by
  decide +kernel

theorem checked21 : (frozenReceipt 20).check (frozenRow 20).band = true := by
  decide +kernel

theorem checked22 : (frozenReceipt 21).check (frozenRow 21).band = true := by
  decide +kernel

theorem checked23 : (frozenReceipt 22).check (frozenRow 22).band = true := by
  decide +kernel

theorem checked24 : (frozenReceipt 23).check (frozenRow 23).band = true := by
  decide +kernel

theorem checked25 : (frozenReceipt 24).check (frozenRow 24).band = true := by
  decide +kernel

theorem checked26 : (frozenReceipt 25).check (frozenRow 25).band = true := by
  decide +kernel

theorem checked27 : (frozenReceipt 26).check (frozenRow 26).band = true := by
  decide +kernel

theorem checked28 : (frozenReceipt 27).check (frozenRow 27).band = true := by
  decide +kernel

theorem checked29 : (frozenReceipt 28).check (frozenRow 28).band = true := by
  decide +kernel

theorem checked30 : (frozenReceipt 29).check (frozenRow 29).band = true := by
  decide +kernel

theorem checked31 : (frozenReceipt 30).check (frozenRow 30).band = true := by
  decide +kernel

theorem checked33 : (frozenReceipt 32).check (frozenRow 32).band = true := by
  decide +kernel

theorem checked34 : (frozenReceipt 33).check (frozenRow 33).band = true := by
  decide +kernel

theorem checked35 : (frozenReceipt 34).check (frozenRow 34).band = true := by
  decide +kernel

theorem checked36 : (frozenReceipt 35).check (frozenRow 35).band = true := by
  decide +kernel

theorem checked37 : (frozenReceipt 36).check (frozenRow 36).band = true := by
  decide +kernel

theorem checked38 : (frozenReceipt 37).check (frozenRow 37).band = true := by
  decide +kernel

end LegendreP2.Proofs.G25
