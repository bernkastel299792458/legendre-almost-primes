import FreqTiles
namespace K1Next.Wide.Tiles.FBlock565_158
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Tail
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def job := plan565.jobs[158]?.getD job565_0
def t0 : Tile := ⟨⟨565, 625, 267/500, 11/14, 353/448, 8231/39872, 725500000000000000000007/5607000000000000000000000, 2, true, 1174267769/125000000, 104233101/125000000, 297417583687/200000000⟩, ⟨true, 1099511627776, 39612068673900300819736784947904253812017/6250000000000000000000000000000000000000000000000, 921806858421069784334363240915597421820047/1000000000000000000000000000000000000000000000000, 9879663523948728077676882691306431394726813/1000000000000000000000000000000000000000000000000⟩⟩
private theorem fee0 : fees t0 = true := by decide +kernel
private theorem valid0 : geometry r565 job (8231/39872) (95/896) t0 = true := by decide +kernel
private def mom0 := momentSound t0 (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : OscillationJob r565 job := by
  apply fromList pe r565 (by decide +kernel) degree565 job (8231/39872) (95/896) 625 [t0] (by decide +kernel) (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact ⟨valid0,fee0,mom0⟩
#print axioms paid
end
end K1Next.Wide.Tiles.FBlock565_158
