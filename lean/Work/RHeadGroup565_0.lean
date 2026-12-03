import FreqAnalytic
namespace K1Next.Wide.Tiles.RHead565_0
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Tail
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def job := plan565.jobs[0]?.getD job565_0
def t0 : Tile := ⟨⟨565, 625, 267/500, 37/200, 83/448, 93647/119616, 584815000000000000000001/801000000000000000000000, 1, false, 61979679/6283180, 914159/628318, 13567649896382581/6283180000000⟩, ⟨false, 2199023255552, 19308243320701223691489241224228499411893/20000000000000000000000000000000000000000000000000, 97238090518704048130124525768847936694809/4000000000000000000000000000000000000000000000000, 201843468206894916706214634055004783122911/2000000000000000000000000000000000000000000000000⟩⟩
private theorem fee0 : fees t0 = true := by decide +kernel
private theorem valid0 : geometry r565 job (93647/119616) (37/200) t0 = true := by decide +kernel
private def mom0 := analyticSound t0 (56838089/2000000) (12177480859/10000000) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : OscillationJob r565 job := by
  apply fromList pe r565 (by decide +kernel) degree565 job (93647/119616) (37/200) 625 [t0] (by decide +kernel) (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact ⟨valid0,fee0,mom0⟩
#print axioms paid
end
end K1Next.Wide.Tiles.RHead565_0

namespace K1Next.Wide.Tiles.RHead565_1
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Tail
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def job := plan565.jobs[1]?.getD job565_0
def t0 : Tile := ⟨⟨565, 625, 267/500, 83/448, 3/16, 1133/1424, 4092203125000000000000007/5607000000000000000000000, 2, true, 33069281/3141590, 914159/628318, 22817976321114159/6283180000000⟩, ⟨false, 17592186044416, 385374589459342337697414118559194395525199/100000000000000000000000000000000000000000000000000, 492756342194010429685200503672230266766259/4000000000000000000000000000000000000000000000000, 31828888947795323616308692688884287668854319/2000000000000000000000000000000000000000000000000⟩⟩
private theorem fee0 : fees t0 = true := by decide +kernel
private theorem valid0 : geometry r565 job (1133/1424) (83/448) t0 = true := by decide +kernel
private def mom0 := analyticSound t0 (15249243/500000) (20480000001/10000000) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : OscillationJob r565 job := by
  apply fromList pe r565 (by decide +kernel) degree565 job (1133/1424) (83/448) 625 [t0] (by decide +kernel) (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact ⟨valid0,fee0,mom0⟩
#print axioms paid
end
end K1Next.Wide.Tiles.RHead565_1

namespace K1Next.Wide.Tiles.RHead565_2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Tail
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def job := plan565.jobs[2]?.getD job565_0
def t0 : Tile := ⟨⟨565, 625, 267/500, 3/16, 85/448, 93337/119616, 582812500000000000000001/801000000000000000000000, 2, true, 61979679/6283180, 914159/628318, 13567649896382581/6283180000000⟩, ⟨false, 2199023255552, 68621660282594555803232662510304639643/6250000000000000000000000000000000000000000000000, 1468796758839933127979669479490617181981/500000000000000000000000000000000000000000000000, 20028507142618975552082773039097754707749/100000000000000000000000000000000000000000000000⟩⟩
private theorem fee0 : fees t0 = true := by decide +kernel
private theorem valid0 : geometry r565 job (93337/119616) (3/16) t0 = true := by decide +kernel
private def mom0 := analyticSound t0 (56838089/2000000) (12177480859/10000000) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : OscillationJob r565 job := by
  apply fromList pe r565 (by decide +kernel) degree565 job (93337/119616) (3/16) 625 [t0] (by decide +kernel) (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact ⟨valid0,fee0,mom0⟩
#print axioms paid
end
end K1Next.Wide.Tiles.RHead565_2

namespace K1Next.Wide.Tiles.RHead565_3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Tail
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def job := plan565.jobs[3]?.getD job565_0
def t0 : Tile := ⟨⟨565, 625, 267/500, 85/448, 43/224, 47431/59808, 4067171875000000000000007/5607000000000000000000000, 2, true, 33069281/3141590, 914159/628318, 22817976321114159/6283180000000⟩, ⟨false, 17592186044416, 239698902802692598110055720839693738963571/100000000000000000000000000000000000000000000000000, 434394001576121798019474045405881143246011/4000000000000000000000000000000000000000000000000, 27942580173120592801935235116877212558895257/2000000000000000000000000000000000000000000000000⟩⟩
private theorem fee0 : fees t0 = true := by decide +kernel
private theorem valid0 : geometry r565 job (47431/59808) (85/448) t0 = true := by decide +kernel
private def mom0 := analyticSound t0 (15249243/500000) (20480000001/10000000) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : OscillationJob r565 job := by
  apply fromList pe r565 (by decide +kernel) degree565 job (47431/59808) (85/448) 625 [t0] (by decide +kernel) (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact ⟨valid0,fee0,mom0⟩
#print axioms paid
end
end K1Next.Wide.Tiles.RHead565_3

namespace K1Next.Wide.Tiles.RHead565_4
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Tail
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def job := plan565.jobs[4]?.getD job565_0
def t0 : Tile := ⟨⟨565, 625, 267/500, 43/224, 87/448, 94819/119616, 4054656250000000000000007/5607000000000000000000000, 2, true, 33069281/3141590, 914159/628318, 22817976321114159/6283180000000⟩, ⟨false, 17592186044416, 302017607785372480623341989753563997138493/100000000000000000000000000000000000000000000000000, 660418555304751470673188114961896193938781/4000000000000000000000000000000000000000000000000, 34796573746106938024351734947642269904461411/2000000000000000000000000000000000000000000000000⟩⟩
private theorem fee0 : fees t0 = true := by decide +kernel
private theorem valid0 : geometry r565 job (94819/119616) (43/224) t0 = true := by decide +kernel
private def mom0 := analyticSound t0 (15249243/500000) (20480000001/10000000) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : OscillationJob r565 job := by
  apply fromList pe r565 (by decide +kernel) degree565 job (94819/119616) (43/224) 625 [t0] (by decide +kernel) (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact ⟨valid0,fee0,mom0⟩
#print axioms paid
end
end K1Next.Wide.Tiles.RHead565_4

namespace K1Next.Wide.Tiles.RHead565_5
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Tail
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def job := plan565.jobs[5]?.getD job565_0
def t0 : Tile := ⟨⟨565, 625, 267/500, 87/448, 11/56, 3949/4984, 4042140625000000000000007/5607000000000000000000000, 2, true, 33069281/3141590, 914159/628318, 22817976321114159/6283180000000⟩, ⟨false, 17592186044416, 363240109595245159914957109973104697016411/100000000000000000000000000000000000000000000000000, 1023079033857021176646758171616563601911347/4000000000000000000000000000000000000000000000000, 43317098368431866831719142359205165850536169/2000000000000000000000000000000000000000000000000⟩⟩
private theorem fee0 : fees t0 = true := by decide +kernel
private theorem valid0 : geometry r565 job (3949/4984) (87/448) t0 = true := by decide +kernel
private def mom0 := analyticSound t0 (15249243/500000) (20480000001/10000000) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : OscillationJob r565 job := by
  apply fromList pe r565 (by decide +kernel) degree565 job (3949/4984) (87/448) 625 [t0] (by decide +kernel) (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact ⟨valid0,fee0,mom0⟩
#print axioms paid
end
end K1Next.Wide.Tiles.RHead565_5

namespace K1Next.Wide.Tiles.RHead565_6
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Tail
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def job := plan565.jobs[6]?.getD job565_0
def t0 : Tile := ⟨⟨565, 625, 267/500, 11/56, 89/448, 31503/39872, 4029625000000000000000007/5607000000000000000000000, 2, true, 33069281/3141590, 914159/628318, 22817976321114159/6283180000000⟩, ⟨false, 17592186044416, 100613780989973187554570022693980828560091/100000000000000000000000000000000000000000000000000, 750932032558956238338181571619782200202639/4000000000000000000000000000000000000000000000000, 30502656536985535287053624202843118485618683/2000000000000000000000000000000000000000000000000⟩⟩
private theorem fee0 : fees t0 = true := by decide +kernel
private theorem valid0 : geometry r565 job (31503/39872) (11/56) t0 = true := by decide +kernel
private def mom0 := analyticSound t0 (15249243/500000) (20480000001/10000000) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : OscillationJob r565 job := by
  apply fromList pe r565 (by decide +kernel) degree565 job (31503/39872) (11/56) 625 [t0] (by decide +kernel) (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact ⟨valid0,fee0,mom0⟩
#print axioms paid
end
end K1Next.Wide.Tiles.RHead565_6

namespace K1Next.Wide.Tiles.RHead565_7
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Tail
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def job := plan565.jobs[7]?.getD job565_0
def t0 : Tile := ⟨⟨565, 625, 267/500, 89/448, 45/224, 47233/59808, 4017109375000000000000007/5607000000000000000000000, 2, true, 33069281/3141590, 914159/628318, 22817976321114159/6283180000000⟩, ⟨false, 17592186044416, 32097855582525910486534107805034911201069/50000000000000000000000000000000000000000000000000, 630881549875154925166127136355399102144739/2000000000000000000000000000000000000000000000000, 237039108567251994777170867223997287416589/12500000000000000000000000000000000000000000000⟩⟩
private theorem fee0 : fees t0 = true := by decide +kernel
private theorem valid0 : geometry r565 job (47233/59808) (89/448) t0 = true := by decide +kernel
private def mom0 := analyticSound t0 (15249243/500000) (20480000001/10000000) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : OscillationJob r565 job := by
  apply fromList pe r565 (by decide +kernel) degree565 job (47233/59808) (89/448) 625 [t0] (by decide +kernel) (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact ⟨valid0,fee0,mom0⟩
#print axioms paid
end
end K1Next.Wide.Tiles.RHead565_7
