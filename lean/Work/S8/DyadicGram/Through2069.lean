import S8.DyadicGram.Through2063

open LegendreP2.Skeleton LegendreP2.Proofs
open ClosedCusp.BucketGram
set_option maxHeartbeats 0
set_option maxRecDepth 250000
set_option Elab.async false

namespace ClosedCusp.DyadicGram.Through2069
def v2069 : List ℕ := [0,100000000000000,200000000000000,250000000000000,341666666666666,401666666666666,464089105339102,536658068734525,598953129541138,665617127339890,731869829592215,798754258750628,865520962453784,923876408455676,974387017156550,1021927615045719,1063285016448457,1101250776443066,1135966578733443,1166710102746961,1194527042088945,1219194888398782,1240885981460653,1259670954754136,1275682360523676,1289385709755305,1301186520844859,1311254656087178,1319879583569392,1327224673899202,1333433641319344,1338673444120866,1343060010281644,1346713118066435,1349740234912332,1352241790807141,1354308718913159,1356014104310396,1357416298896196,1358566600111325,1359506454931489,1360271418881722,1360892110198709,1361393852338959,1361798327559872,1362123645689119,1362384847129015,1362594217603313,1362761664115902,1362895228715248,1363001496375439,1363085811375334,1363152537659885,1363205221715687,1363246725926652,1363279360571526,1363304975394413,1363325045108131,1363340740349841,1363352989168361,1363362528043630,1363369941153643,1363375690558932]
theorem ok2069 : check radii.toArray Through2063.v2063.toArray v2069.toArray 2069 12=true :=
  Stream.cert (by decide +kernel)
def block : List Row := [⟨2069,12,v2069.toArray⟩]
def ps : List ℕ := [2069,2063,2053,2039,2029,2027,2017,2011,2003,1999,1997,1993,1987,1979,1973,1951,1949,1933,1931,1913,1907,1901,1889,1879,1877,1873,1871,1867,1861,1847,1831,1823,1811,1801,1789,1787,1783,1777,1759,1753,1747,1741,1733,1723,1721,1709,1699,1697,1693,1669,1667,1663,1657,1637,1627,1621,1619,1613,1609,1607,1601,1597,1583,1579,1571,1567,1559,1553,1549,1543,1531,1523,1511,1499,1493,1489,1487,1483,1481,1471,1459,1453,1451,1447,1439,1433,1429,1427,1423,1409,1399,1381,1373,1367,1361,1327,1321,1319,1307,1303,1301,1297,1291,1289,1283,1279,1277,1259,1249,1237,1231,1229,1223,1217,1213,1201,1193,1187,1181,1171,1163,1153,1151,1129,1123,1117,1109,1103,1097,1093,1091,1087,1069,1063,1061,1051,1049,1039,1033,1031,1021,1019,1013,1009,997,991,983,977,971,967,953,947,941,937,929,919,911,907,887,883,881,877,863,859,857,853,839,829,827,823,821,811,809,797,787,773,769,761,757,751,743,739,733,727,719,709,701,691,683,677,673,661,659,653,647,643,641,631,619,617,613,607,601,599,593,587,577,571,569,563,557,547,541,523,521,509,503,499,491,487,479,467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7,5,3,2]
private theorem prime2069 : Nat.Prime 2069 := by norm_num
theorem prime : ∀ p ∈ ps, p.Prime := List.forall_mem_cons.mpr ⟨prime2069,Through2063.prime⟩
theorem ordered : ps.Pairwise (· > ·) := List.isChain_iff_pairwise.mp (by decide +kernel)
theorem numeric : stages radii.toArray Through2063.v2063.toArray block=true := Bool.and_eq_true_iff.mpr ⟨ok2069,rfl⟩
theorem valid : Valid 100000000000000 radii.toArray v2069.toArray ps :=
  increasingRows block prime ordered Through2063.valid numeric
private theorem below : ∀ p ∈ ps, p < 2070 := by
  have ok : ps.all (fun p => decide (p < 2070)) = true := by decide +kernel
  exact fun p hp => of_decide_eq_true (List.all_eq_true.mp ok p hp)
theorem fee39 : ((54342664004453/4000000000000 : ℚ) : ℝ) ≤ gram (gramSupport (549755813888 : ℝ) 2070) := by
  apply increasingQuote (i:=39) valid prime ordered below
  · decide
  · decide +kernel
  · decide +kernel
theorem fee40 : ((1359506454931489/100000000000000 : ℚ) : ℝ) ≤ gram (gramSupport (1099511627776 : ℝ) 2070) := by
  apply increasingQuote (i:=40) valid prime ordered below
  · decide
  · decide +kernel
  · decide +kernel
theorem fee41 : ((680135709440861/50000000000000 : ℚ) : ℝ) ≤ gram (gramSupport (2199023255552 : ℝ) 2070) := by
  apply increasingQuote (i:=41) valid prime ordered below
  · decide
  · decide +kernel
  · decide +kernel
theorem fee42 : ((1360892110198709/100000000000000 : ℚ) : ℝ) ≤ gram (gramSupport (4398046511104 : ℝ) 2070) := by
  apply increasingQuote (i:=42) valid prime ordered below
  · decide
  · decide +kernel
  · decide +kernel
theorem fee43 : ((1361393852338959/100000000000000 : ℚ) : ℝ) ≤ gram (gramSupport (8796093022208 : ℝ) 2070) := by
  apply increasingQuote (i:=43) valid prime ordered below
  · decide
  · decide +kernel
  · decide +kernel
theorem fee44 : ((21278098868123/1562500000000 : ℚ) : ℝ) ≤ gram (gramSupport (17592186044416 : ℝ) 2070) := by
  apply increasingQuote (i:=44) valid prime ordered below
  · decide
  · decide +kernel
  · decide +kernel
theorem fee45 : ((1362123645689119/100000000000000 : ℚ) : ℝ) ≤ gram (gramSupport (35184372088832 : ℝ) 2070) := by
  apply increasingQuote (i:=45) valid prime ordered below
  · decide
  · decide +kernel
  · decide +kernel
theorem fee46 : ((272476969425803/20000000000000 : ℚ) : ℝ) ≤ gram (gramSupport (70368744177664 : ℝ) 2070) := by
  apply increasingQuote (i:=46) valid prime ordered below
  · decide
  · decide +kernel
  · decide +kernel
theorem fee47 : ((1362594217603313/100000000000000 : ℚ) : ℝ) ≤ gram (gramSupport (140737488355328 : ℝ) 2070) := by
  apply increasingQuote (i:=47) valid prime ordered below
  · decide
  · decide +kernel
  · decide +kernel
theorem fee48 : ((681380832057951/50000000000000 : ℚ) : ℝ) ≤ gram (gramSupport (281474976710656 : ℝ) 2070) := by
  apply increasingQuote (i:=48) valid prime ordered below
  · decide
  · decide +kernel
  · decide +kernel
theorem fee49 : ((85180951794703/6250000000000 : ℚ) : ℝ) ≤ gram (gramSupport (562949953421312 : ℝ) 2070) := by
  apply increasingQuote (i:=49) valid prime ordered below
  · decide
  · decide +kernel
  · decide +kernel
theorem fee50 : ((1363001496375439/100000000000000 : ℚ) : ℝ) ≤ gram (gramSupport (1125899906842624 : ℝ) 2070) := by
  apply increasingQuote (i:=50) valid prime ordered below
  · decide
  · decide +kernel
  · decide +kernel
theorem fee51 : ((681542905687667/50000000000000 : ℚ) : ℝ) ≤ gram (gramSupport (2251799813685248 : ℝ) 2070) := by
  apply increasingQuote (i:=51) valid prime ordered below
  · decide
  · decide +kernel
  · decide +kernel
#print axioms valid
end ClosedCusp.DyadicGram.Through2069
