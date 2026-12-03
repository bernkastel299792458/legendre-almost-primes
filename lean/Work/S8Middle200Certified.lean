import S8Middle200Core
import S8Middle200Late
import S8Middle200Moving
import S8Middle200Plans
import WindowUnion

-- SmoothPrices.MiddleAux.R200Light.Physical0
section
namespace ClosedCusp.Aux200LightFunding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block0 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 0 ≤ i) (hi : i < 18) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt0.paid pe
  · exact Aux200Receipt3.paid pe
  · exact Aux200Receipt6.paid pe
  · exact Aux200Receipt9.paid pe
  · exact Aux200Receipt12.paid pe
  · exact Aux200Receipt15.paid pe
  · exact Aux200Receipt18.paid pe
  · exact Aux200Receipt21.paid pe
  · exact Aux200Receipt24.paid pe
  · exact Aux200Receipt27.paid pe
  · exact Aux200Receipt30.paid pe
  · exact Aux200Receipt33.paid pe
  · exact Aux200Receipt36.paid pe
  · exact Aux200Receipt39.paid pe
  · exact Aux200Receipt42.paid pe
  · exact Aux200Receipt45.paid pe
  · exact Aux200Receipt48.paid pe
  · exact Aux200Receipt51.paid pe
theorem block18 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 18 ≤ i) (hi : i < 36) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt54.paid pe
  · exact Aux200Receipt57.paid pe
  · exact Aux200Receipt60.paid pe
  · exact Aux200Receipt63.paid pe
  · exact Aux200Receipt66.paid pe
  · exact Aux200Receipt69.paid pe
  · exact Aux200Receipt72.paid pe
  · exact Aux200Receipt75.paid pe
  · exact Aux200Receipt78.paid pe
  · exact Aux200Receipt81.paid pe
  · exact Aux200Receipt84.paid pe
  · exact Aux200Receipt87.paid pe
  · exact Aux200Receipt90.paid pe
  · exact Aux200Receipt93.paid pe
  · exact Aux200Receipt96.paid pe
  · exact Aux200Receipt99.paid pe
  · exact Aux200Receipt102.paid pe
  · exact Aux200Receipt105.paid pe
theorem block36 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 36 ≤ i) (hi : i < 54) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt108.paid pe
  · exact Aux200Receipt111.paid pe
  · exact Aux200Receipt114.paid pe
  · exact Aux200Receipt117.paid pe
  · exact Aux200Receipt120.paid pe
  · exact Aux200Receipt123.paid pe
  · exact Aux200Receipt126.paid pe
  · exact Aux200Receipt129.paid pe
  · exact Aux200Receipt132.paid pe
  · exact Aux200Receipt135.paid pe
  · exact Aux200Receipt138.paid pe
  · exact Aux200Receipt141.paid pe
  · exact Aux200Receipt144.paid pe
  · exact Aux200Receipt147.paid pe
  · exact Aux200Receipt150.paid pe
  · exact Aux200Receipt153.paid pe
  · exact Aux200Receipt156.paid pe
  · exact Aux200Receipt159.paid pe
theorem block54 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 54 ≤ i) (hi : i < 72) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt162.paid pe
  · exact Aux200Receipt165.paid pe
  · exact Aux200Receipt168.paid pe
  · exact Aux200Receipt171.paid pe
  · exact Aux200Receipt174.paid pe
  · exact Aux200Receipt177.paid pe
  · exact Aux200Receipt180.paid pe
  · exact Aux200Receipt183.paid pe
  · exact Aux200Receipt186.paid pe
  · exact Aux200Receipt189.paid pe
  · exact Aux200Receipt192.paid pe
  · exact Aux200Receipt195.paid pe
  · exact Aux200Receipt198.paid pe
  · exact Aux200Receipt201.paid pe
  · exact Aux200Receipt204.paid pe
  · exact Aux200Receipt207.paid pe
  · exact Aux200Receipt210.paid pe
  · exact Aux200Receipt213.paid pe
theorem block72 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 72 ≤ i) (hi : i < 90) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt216.paid pe
  · exact Aux200Receipt219.paid pe
  · exact Aux200Receipt222.paid pe
  · exact Aux200Receipt225.paid pe
  · exact Aux200Receipt228.paid pe
  · exact Aux200Receipt231.paid pe
  · exact Aux200Receipt234.paid pe
  · exact Aux200Receipt237.paid pe
  · exact Aux200Receipt240.paid pe
  · exact Aux200Receipt243.paid pe
  · exact Aux200Receipt246.paid pe
  · exact Aux200Receipt249.paid pe
  · exact Aux200Receipt252.paid pe
  · exact Aux200Receipt255.paid pe
  · exact Aux200Receipt258.paid pe
  · exact Aux200Receipt261.paid pe
  · exact Aux200Receipt264.paid pe
  · exact Aux200Receipt267.paid pe
theorem block90 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 90 ≤ i) (hi : i < 108) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt270.paid pe
  · exact Aux200Receipt273.paid pe
  · exact Aux200Receipt276.paid pe
  · exact Aux200Receipt279.paid pe
  · exact Aux200Receipt282.paid pe
  · exact Aux200Receipt285.paid pe
  · exact Aux200Receipt288.paid pe
  · exact Aux200Receipt291.paid pe
  · exact Aux200Receipt294.paid pe
  · exact Aux200Receipt297.paid pe
  · exact Aux200Receipt300.paid pe
  · exact Aux200Receipt303.paid pe
  · exact Aux200Receipt306.paid pe
  · exact Aux200Receipt309.paid pe
  · exact Aux200Receipt312.paid pe
  · exact Aux200Receipt315.paid pe
  · exact Aux200Receipt318.paid pe
  · exact Aux200Receipt321.paid pe
theorem block108 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 108 ≤ i) (hi : i < 126) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt324.paid pe
  · exact Aux200Receipt327.paid pe
  · exact Aux200Receipt330.paid pe
  · exact Aux200Receipt333.paid pe
  · exact Aux200Receipt336.paid pe
  · exact Aux200Receipt339.paid pe
  · exact Aux200Receipt342.paid pe
  · exact Aux200Receipt345.paid pe
  · exact Aux200Receipt348.paid pe
  · exact Aux200Receipt351.paid pe
  · exact Aux200Receipt354.paid pe
  · exact Aux200Receipt357.paid pe
  · exact Aux200Receipt360.paid pe
  · exact Aux200Receipt364.paid pe
  · exact Aux200Receipt368.paid pe
  · exact Aux200Receipt372.paid pe
  · exact Aux200Receipt376.paid pe
  · exact Aux200Receipt380.paid pe
theorem block126 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 126 ≤ i) (hi : i < 144) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt384.paid pe
  · exact Aux200Receipt388.paid pe
  · exact Aux200Receipt392.paid pe
  · exact Aux200Receipt396.paid pe
  · exact Aux200Receipt400.paid pe
  · exact Aux200Receipt404.paid pe
  · exact Aux200Receipt408.paid pe
  · exact Aux200Receipt412.paid pe
  · exact Aux200Receipt416.paid pe
  · exact Aux200Receipt420.paid pe
  · exact Aux200Receipt424.paid pe
  · exact Aux200Receipt428.paid pe
  · exact Aux200Receipt432.paid pe
  · exact Aux200Receipt436.paid pe
  · exact Aux200Receipt440.paid pe
  · exact Aux200Receipt444.paid pe
  · exact Aux200Receipt448.paid pe
  · exact Aux200Receipt452.paid pe
theorem block144 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 144 ≤ i) (hi : i < 162) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt456.paid pe
  · exact Aux200Receipt460.paid pe
  · exact Aux200Receipt464.paid pe
  · exact Aux200Receipt468.paid pe
  · exact Aux200Receipt472.paid pe
  · exact Aux200Receipt476.paid pe
  · exact Aux200Receipt480.paid pe
  · exact Aux200Receipt484.paid pe
  · exact Aux200Receipt488.paid pe
  · exact Aux200Receipt492.paid pe
  · exact Aux200Receipt496.paid pe
  · exact Aux200Receipt500.paid pe
  · exact Aux200Receipt504.paid pe
  · exact Aux200Receipt508.paid pe
  · exact Aux200Receipt512.paid pe
  · exact Aux200Receipt516.paid pe
  · exact Aux200Receipt520.paid pe
  · exact Aux200Receipt524.paid pe
theorem block162 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 162 ≤ i) (hi : i < 180) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt528.paid pe
  · exact Aux200Receipt532.paid pe
  · exact Aux200Receipt536.paid pe
  · exact Aux200Receipt540.paid pe
  · exact Aux200Receipt544.paid pe
  · exact Aux200Receipt548.paid pe
  · exact Aux200Receipt552.paid pe
  · exact Aux200Receipt556.paid pe
  · exact Aux200Receipt560.paid pe
  · exact Aux200Receipt564.paid pe
  · exact Aux200Receipt568.paid pe
  · exact Aux200Receipt572.paid pe
  · exact Aux200Receipt576.paid pe
  · exact Aux200Receipt580.paid pe
  · exact Aux200Receipt584.paid pe
  · exact Aux200Receipt588.paid pe
  · exact Aux200Receipt592.paid pe
  · exact Aux200Receipt596.paid pe
#print axioms block162
end ClosedCusp.Aux200LightFunding
end

-- SmoothPrices.MiddleAux.R200Light.Physical180
section
namespace ClosedCusp.Aux200LightFunding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block180 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 180 ≤ i) (hi : i < 198) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt600.paid pe
  · exact Aux200Receipt604.paid pe
  · exact Aux200Receipt608.paid pe
  · exact Aux200Receipt612.paid pe
  · exact Aux200Receipt616.paid pe
  · exact Aux200Receipt620.paid pe
  · exact Aux200Receipt624.paid pe
  · exact Aux200Receipt628.paid pe
  · exact Aux200Receipt632.paid pe
  · exact Aux200Receipt636.paid pe
  · exact Aux200Receipt640.paid pe
  · exact Aux200Receipt644.paid pe
  · exact Aux200Receipt648.paid pe
  · exact Aux200Receipt652.paid pe
  · exact Aux200Receipt656.paid pe
  · exact Aux200Receipt660.paid pe
  · exact Aux200Receipt664.paid pe
  · exact Aux200Receipt668.paid pe
theorem block198 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 198 ≤ i) (hi : i < 216) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt672.paid pe
  · exact Aux200Receipt676.paid pe
  · exact Aux200Receipt680.paid pe
  · exact Aux200Receipt684.paid pe
  · exact Aux200Receipt688.paid pe
  · exact Aux200Receipt692.paid pe
  · exact Aux200Receipt696.paid pe
  · exact Aux200Receipt700.paid pe
  · exact Aux200Receipt704.paid pe
  · exact Aux200Receipt708.paid pe
  · exact Aux200Receipt712.paid pe
  · exact Aux200Receipt716.paid pe
  · exact Aux200Receipt720.paid pe
  · exact Aux200Receipt724.paid pe
  · exact Aux200Receipt728.paid pe
  · exact Aux200Receipt732.paid pe
  · exact Aux200Receipt736.paid pe
  · exact Aux200Receipt740.paid pe
theorem block216 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 216 ≤ i) (hi : i < 234) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt744.paid pe
  · exact Aux200Receipt748.paid pe
  · exact Aux200Receipt752.paid pe
  · exact Aux200Receipt756.paid pe
  · exact Aux200Receipt760.paid pe
  · exact Aux200Receipt764.paid pe
  · exact Aux200Receipt768.paid pe
  · exact Aux200Receipt772.paid pe
  · exact Aux200Receipt776.paid pe
  · exact Aux200Receipt780.paid pe
  · exact Aux200Receipt784.paid pe
  · exact Aux200Receipt788.paid pe
  · exact Aux200Receipt792.paid pe
  · exact Aux200Receipt796.paid pe
  · exact Aux200Receipt800.paid pe
  · exact Aux200Receipt804.paid pe
  · exact Aux200Receipt808.paid pe
  · exact Aux200Receipt812.paid pe
theorem block234 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 234 ≤ i) (hi : i < 252) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt816.paid pe
  · exact Aux200Receipt820.paid pe
  · exact Aux200Receipt824.paid pe
  · exact Aux200Receipt828.paid pe
  · exact Aux200Receipt832.paid pe
  · exact Aux200Receipt836.paid pe
  · exact Aux200Receipt840.paid pe
  · exact Aux200Receipt844.paid pe
  · exact Aux200Receipt848.paid pe
  · exact Aux200Receipt852.paid pe
  · exact Aux200Receipt856.paid pe
  · exact Aux200Receipt860.paid pe
  · exact Aux200Receipt864.paid pe
  · exact Aux200Receipt868.paid pe
  · exact Aux200Receipt872.paid pe
  · exact Aux200Receipt876.paid pe
  · exact Aux200Receipt880.paid pe
  · exact Aux200Receipt884.paid pe
theorem block252 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 252 ≤ i) (hi : i < 270) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt888.paid pe
  · exact Aux200Receipt892.paid pe
  · exact Aux200Receipt896.paid pe
  · exact Aux200Receipt900.paid pe
  · exact Aux200Receipt904.paid pe
  · exact Aux200Receipt908.paid pe
  · exact Aux200Receipt912.paid pe
  · exact Aux200Receipt916.paid pe
  · exact Aux200Receipt920.paid pe
  · exact Aux200Receipt924.paid pe
  · exact Aux200Receipt928.paid pe
  · exact Aux200Receipt932.paid pe
  · exact Aux200Receipt936.paid pe
  · exact Aux200Receipt940.paid pe
  · exact Aux200Receipt944.paid pe
  · exact Aux200Receipt948.paid pe
  · exact Aux200Receipt952.paid pe
  · exact Aux200Receipt956.paid pe
theorem block270 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 270 ≤ i) (hi : i < 288) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200PureFixed960.paid pe
  · exact Aux200PureFixed964.paid pe
  · exact Aux200Receipt968.paid pe
  · exact Aux200Receipt972.paid pe
  · exact Aux200Receipt976.paid pe
  · exact Aux200Receipt980.paid pe
  · exact Aux200Receipt984.paid pe
  · exact Aux200Receipt988.paid pe
  · exact Aux200Receipt992.paid pe
  · exact Aux200Receipt996.paid pe
  · exact Aux200Receipt1000.paid pe
  · exact Aux200Receipt1004.paid pe
  · exact Aux200Receipt1008.paid pe
  · exact Aux200Receipt1012.paid pe
  · exact Aux200Receipt1016.paid pe
  · exact Aux200Receipt1020.paid pe
  · exact Aux200Receipt1024.paid pe
  · exact Aux200Receipt1028.paid pe
theorem block288 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 288 ≤ i) (hi : i < 306) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt1032.paid pe
  · exact Aux200Receipt1036.paid pe
  · exact Aux200Receipt1040.paid pe
  · exact Aux200Receipt1044.paid pe
  · exact Aux200Receipt1048.paid pe
  · exact Aux200Receipt1052.paid pe
  · exact Aux200Receipt1056.paid pe
  · exact Aux200Receipt1060.paid pe
  · exact Aux200Receipt1064.paid pe
  · exact Aux200Receipt1068.paid pe
  · exact Aux200Receipt1072.paid pe
  · exact Aux200Receipt1076.paid pe
  · exact Aux200Receipt1080.paid pe
  · exact Aux200Receipt1084.paid pe
  · exact Aux200Receipt1088.paid pe
  · exact Aux200Receipt1092.paid pe
  · exact Aux200Receipt1096.paid pe
  · exact Aux200Receipt1100.paid pe
theorem block306 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 306 ≤ i) (hi : i < 324) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt1104.paid pe
  · exact Aux200Receipt1108.paid pe
  · exact Aux200Receipt1112.paid pe
  · exact Aux200Receipt1116.paid pe
  · exact Aux200Receipt1120.paid pe
  · exact Aux200Receipt1124.paid pe
  · exact Aux200Receipt1128.paid pe
  · exact Aux200Receipt1132.paid pe
  · exact Aux200Receipt1136.paid pe
  · exact Aux200Receipt1140.paid pe
  · exact Aux200Receipt1144.paid pe
  · exact Aux200Receipt1148.paid pe
  · exact Aux200Receipt1152.paid pe
  · exact Aux200Receipt1156.paid pe
  · exact Aux200Receipt1160.paid pe
  · exact Aux200Receipt1164.paid pe
  · exact Aux200Receipt1168.paid pe
  · exact Aux200Receipt1172.paid pe
theorem block324 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 324 ≤ i) (hi : i < 342) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt1176.paid pe
  · exact Aux200Receipt1180.paid pe
  · exact Aux200Receipt1184.paid pe
  · exact Aux200Receipt1188.paid pe
  · exact Aux200Receipt1192.paid pe
  · exact Aux200Receipt1196.paid pe
  · exact Aux200Receipt1200.paid pe
  · exact Aux200Receipt1204.paid pe
  · exact Aux200Receipt1208.paid pe
  · exact Aux200Receipt1212.paid pe
  · exact Aux200Receipt1216.paid pe
  · exact Aux200Receipt1220.paid pe
  · exact Aux200Receipt1224.paid pe
  · exact Aux200Receipt1228.paid pe
  · exact Aux200Receipt1232.paid pe
  · exact Aux200Receipt1236.paid pe
  · exact Aux200Receipt1240.paid pe
  · exact Aux200Receipt1244.paid pe
theorem block342 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 342 ≤ i) (hi : i < 360) :
    PrimeHeightJob Aux200Light.row Aux200Light.job (Aux200Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux200Receipt1248.paid pe
  · exact Aux200Receipt1252.paid pe
  · exact Aux200Receipt1256.paid pe
  · exact Aux200Receipt1260.paid pe
  · exact Aux200Receipt1264.paid pe
  · exact Aux200Receipt1268.paid pe
  · exact Aux200Receipt1272.paid pe
  · exact Aux200Receipt1276.paid pe
  · exact Aux200Receipt1280.paid pe
  · exact Aux200Receipt1284.paid pe
  · exact Aux200Receipt1288.paid pe
  · exact Aux200Receipt1292.paid pe
  · exact Aux200Receipt1296.paid pe
  · exact Aux200Receipt1300.paid pe
  · exact Aux200Receipt1304.paid pe
  · exact Aux200Receipt1308.paid pe
  · exact Aux200Receipt1312.paid pe
  · exact Aux200Receipt1316.paid pe
#print axioms block342
end ClosedCusp.Aux200LightFunding
end

-- SmoothPrices.MiddleAux.R200Light.Complete
section
namespace ClosedCusp.Aux200LightFunding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
open Aux200Light
theorem paid (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈steps) : PrimeHeightJob row job s := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
  have sz : steps.length=711 := by decide +kernel
  have claim : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
    by_cases c : i < 18
    · exact block0 pe i (by omega) c
    by_cases c : i < 36
    · exact block18 pe i (by omega) c
    by_cases c : i < 54
    · exact block36 pe i (by omega) c
    by_cases c : i < 72
    · exact block54 pe i (by omega) c
    by_cases c : i < 90
    · exact block72 pe i (by omega) c
    by_cases c : i < 108
    · exact block90 pe i (by omega) c
    by_cases c : i < 126
    · exact block108 pe i (by omega) c
    by_cases c : i < 144
    · exact block126 pe i (by omega) c
    by_cases c : i < 162
    · exact block144 pe i (by omega) c
    by_cases c : i < 180
    · exact block162 pe i (by omega) c
    by_cases c : i < 198
    · exact block180 pe i (by omega) c
    by_cases c : i < 216
    · exact block198 pe i (by omega) c
    by_cases c : i < 234
    · exact block216 pe i (by omega) c
    by_cases c : i < 252
    · exact block234 pe i (by omega) c
    by_cases c : i < 270
    · exact block252 pe i (by omega) c
    by_cases c : i < 288
    · exact block270 pe i (by omega) c
    by_cases c : i < 306
    · exact block288 pe i (by omega) c
    by_cases c : i < 324
    · exact block306 pe i (by omega) c
    by_cases c : i < 342
    · exact block324 pe i (by omega) c
    by_cases c : i < 360
    · exact block342 pe i (by omega) c
    by_cases c : i < 378
    · exact block360 pe i (by omega) c
    by_cases c : i < 396
    · exact block378 pe i (by omega) c
    by_cases c : i < 414
    · exact block396 pe i (by omega) c
    by_cases c : i < 432
    · exact block414 pe i (by omega) c
    by_cases c : i < 450
    · exact block432 pe i (by omega) c
    by_cases c : i < 468
    · exact block450 pe i (by omega) c
    by_cases c : i < 486
    · exact block468 pe i (by omega) c
    by_cases c : i < 504
    · exact block486 pe i (by omega) c
    by_cases c : i < 522
    · exact block504 pe i (by omega) c
    by_cases c : i < 540
    · exact block522 pe i (by omega) c
    by_cases c : i < 558
    · exact block540 pe i (by omega) c
    by_cases c : i < 576
    · exact block558 pe i (by omega) c
    by_cases c : i < 594
    · exact block576 pe i (by omega) c
    by_cases c : i < 612
    · exact block594 pe i (by omega) c
    by_cases c : i < 630
    · exact block612 pe i (by omega) c
    by_cases c : i < 648
    · exact block630 pe i (by omega) c
    by_cases c : i < 666
    · exact block648 pe i (by omega) c
    by_cases c : i < 684
    · exact block666 pe i (by omega) c
    by_cases c : i < 702
    · exact block684 pe i (by omega) c
    exact block702 pe i (by omega) (by omega)
  simpa only [List.getElem?_eq_getElem hi,Option.getD_some] using claim
theorem debit (pe : LegendreInputs.PrimeEstimates) : LocalFunds.Debited row NativeFunding23.gain :=
  Aux200Light.debit (paid pe)
theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n) (on : row.Contains (logX n)) : Good n := by
  apply LocalFunds.onWindow pe (NativeFunding23.credit pe) (by decide +kernel) NativeFunding23.degree (by decide +kernel) ?_ (debit pe) n hn on
  intro t ht; change t ∈ some (204:ℚ) at ht
  have e : 204=t := by simpa using ht
  rw [← e] <;> decide +kernel

#print axioms good
end ClosedCusp.Aux200LightFunding
end

namespace LegendreP2.S8Progress
theorem p200 (pe : LegendreInputs.PrimeEstimates) : ConsecutiveSquares.WindowUnion.Paid 200 201 :=
  ConsecutiveSquares.WindowUnion.ofBand rfl rfl (ClosedCusp.Aux200LightFunding.good pe)
#print axioms p200
end LegendreP2.S8Progress
