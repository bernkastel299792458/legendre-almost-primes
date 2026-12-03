import FreqTiles
namespace K1Next.Wide.Tiles.FBlock565_159
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Tail
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def job := plan565.jobs[159]?.getD job565_0
def t0 : Tile := ⟨⟨565, 625, 267/500, 353/448, 177/224, 12101/59808, 712984375000000000000007/5607000000000000000000000, 2, true, 1174267769/125000000, 104233101/125000000, 297417583687/200000000⟩, ⟨true, 1099511627776, 273548113203077683804141548392890219463521/25000000000000000000000000000000000000000000000000, 673958254774251917193954820584128405859633/1000000000000000000000000000000000000000000000000, 5227251918798101227636944479852926284695919/500000000000000000000000000000000000000000000000⟩⟩
private theorem fee0 : fees t0 = true := by decide +kernel
private theorem valid0 : geometry r565 job (12101/59808) (569/5600) t0 = true := by decide +kernel
private def mom0 := momentSound t0 (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : OscillationJob r565 job := by
  apply fromList pe r565 (by decide +kernel) degree565 job (12101/59808) (569/5600) 625 [t0] (by decide +kernel) (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact ⟨valid0,fee0,mom0⟩
#print axioms paid
end
end K1Next.Wide.Tiles.FBlock565_159
