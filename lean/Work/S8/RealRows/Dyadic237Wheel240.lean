import S8.RealRows.Dyadic237Plan
import S8.SumWheel293
namespace ClosedCusp.Dyadic237.Wheel
open LegendreP2.Skeleton LegendreP2.Proofs
set_option maxRecDepth 380000
set_option maxHeartbeats 0
namespace B95S2
def caps : List (ℕ × ℕ) := [(876,159),(877,160),(890,161),(891,162),(892,163),(908,164),(909,165),(911,166),(913,166),(915,166),(917,166),(920,166),(922,166),(924,166),(927,166),(929,166),(930,166),(931,167),(932,168),(933,169),(934,170),(936,170),(939,170),(941,170),(943,170),(946,170),(948,170),(951,170),(952,170),(953,171),(955,173),(958,173),(960,173),(963,173),(965,173),(968,173),(969,174),(970,175),(972,176),(975,176),(977,176),(980,176),(982,176)]
def refs : List (ℕ × ℕ) := [(83,624),(83,624),(84,624),(84,624),(84,624),(85,624),(85,624),(86,624),(86,624),(86,624),(86,624),(86,624),(86,624),(86,624),(86,624),(86,624),(86,624),(86,624),(86,624),(86,624),(86,624),(87,624),(87,624),(87,624),(87,624),(87,624),(87,624),(87,624),(87,624),(87,624),(2,86),(88,624),(88,624),(88,624),(88,624),(88,624),(88,624),(88,624),(1,87),(89,624),(89,624),(89,624),(89,624)]
theorem paid : PrimeHeightJob r job95 (job95.block.steps[2]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B95S2
namespace B95S3
def caps : List (ℕ × ℕ) := [(829,152),(842,153),(843,154),(844,155),(860,156),(861,157),(862,158),(865,159),(869,159),(874,159),(876,159),(877,160),(878,161),(882,161),(887,161),(890,161),(891,162),(892,163),(896,164),(900,164),(905,164),(908,164),(909,165),(914,166),(919,166),(923,166),(928,166),(930,166),(933,169)]
def refs : List (ℕ × ℕ) := [(80,624),(81,624),(81,624),(81,624),(82,624),(82,624),(82,624),(83,624),(83,624),(83,624),(83,624),(83,624),(83,624),(84,624),(84,624),(84,624),(84,624),(84,624),(85,624),(85,624),(85,624),(85,624),(85,624),(86,624),(86,624),(86,624),(86,624),(86,624),(86,624)]
theorem paid : PrimeHeightJob r job95 (job95.block.steps[3]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B95S3
namespace B95S4
def caps : List (ℕ × ℕ) := [(809,149),(812,150),(822,151),(826,151),(828,151),(829,152),(830,153),(834,153),(838,153),(842,153),(843,154),(844,155),(847,156),(851,156),(855,156),(859,156),(860,156),(861,157),(862,158),(864,159),(868,159),(872,159),(876,159),(877,160),(881,161),(885,161)]
def refs : List (ℕ × ℕ) := [(79,624),(1,78),(0,79),(80,624),(80,624),(80,624),(2,79),(81,624),(81,624),(81,624),(81,624),(81,624),(82,624),(82,624),(82,624),(82,624),(82,624),(82,624),(82,624),(83,624),(83,624),(83,624),(83,624),(83,624),(84,624),(84,624)]
theorem paid : PrimeHeightJob r job95 (job95.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B95S4
namespace B96S0
def caps : List (ℕ × ℕ) := [(808,148),(809,149),(812,150),(817,151),(825,151),(829,152),(834,153),(842,153),(843,154),(850,156),(859,156),(861,157),(862,158),(867,159)]
def refs : List (ℕ × ℕ) := [(79,624),(79,624),(1,78),(0,79),(80,624),(80,624),(81,624),(81,624),(81,624),(82,624),(82,624),(82,624),(82,624),(83,624)]
theorem paid : PrimeHeightJob r job96 (job96.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B96S0
namespace B96S4
def caps : List (ℕ × ℕ) := [(687,128),(702,129),(703,130),(704,131),(706,131),(708,131),(709,131),(711,131),(713,131),(714,131),(715,132),(716,133),(718,133),(720,133),(722,133),(723,133),(725,133),(726,133),(727,134),(729,135),(730,135),(732,135),(734,135),(736,135),(738,135),(739,136),(741,137),(743,137),(745,137),(747,137),(748,137),(750,137),(752,139),(754,139),(756,139),(758,139)]
def refs : List (ℕ × ℕ) := [(70,624),(71,624),(71,624),(71,624),(72,624),(72,624),(72,624),(72,624),(72,624),(72,624),(72,624),(72,624),(73,624),(73,624),(73,624),(73,624),(73,624),(73,624),(73,624),(74,624),(74,624),(74,624),(74,624),(74,624),(74,624),(74,624),(75,624),(75,624),(75,624),(75,624),(75,624),(75,624),(75,624),(76,624),(76,624),(76,624)]
theorem paid : PrimeHeightJob r job96 (job96.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B96S4
namespace B96S5
def caps : List (ℕ × ℕ) := [(685,127),(686,127),(687,128),(688,129),(690,129),(691,129),(693,129),(695,129),(697,129),(698,129),(700,129),(702,129),(703,130),(705,131),(707,131),(708,131),(710,131),(712,131),(714,131),(715,132),(717,133),(719,133),(721,133),(722,133),(724,133),(726,133),(727,134),(728,135),(729,135),(731,135),(733,135),(735,135),(736,135),(738,135)]
def refs : List (ℕ × ℕ) := [(70,624),(70,624),(70,624),(0,69),(71,624),(71,624),(71,624),(71,624),(71,624),(71,624),(71,624),(71,624),(71,624),(72,624),(72,624),(72,624),(72,624),(72,624),(72,624),(72,624),(73,624),(73,624),(73,624),(73,624),(73,624),(73,624),(73,624),(73,624),(74,624),(74,624),(74,624),(74,624),(74,624),(74,624)]
theorem paid : PrimeHeightJob r job96 (job96.block.steps[5]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B96S5
namespace B97S0
def caps : List (ℕ × ℕ) := [(673,125),(674,126),(681,127),(684,127),(686,127),(687,128),(691,129),(694,129),(697,129),(701,129),(702,129),(703,130),(704,131),(708,131),(711,131),(714,131),(715,132),(718,133),(721,133),(725,133),(726,133),(728,135),(732,135)]
def refs : List (ℕ × ℕ) := [(69,624),(69,624),(70,624),(70,624),(70,624),(70,624),(71,624),(71,624),(71,624),(71,624),(71,624),(71,624),(71,624),(72,624),(72,624),(72,624),(72,624),(73,624),(73,624),(73,624),(73,624),(73,624),(74,624)]
theorem paid : PrimeHeightJob r job97 (job97.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B97S0
namespace B97S3
def caps : List (ℕ × ℕ) := [(596,111),(597,112),(604,113),(607,113),(608,113),(609,114),(610,115),(612,115),(615,115),(618,115),(620,115),(621,116),(624,116),(627,116),(630,116),(631,117),(633,118),(636,118),(639,118),(642,118),(644,120),(645,121),(648,121)]
def refs : List (ℕ × ℕ) := [(63,624),(63,624),(64,624),(64,624),(64,624),(64,624),(64,624),(65,624),(65,624),(65,624),(65,624),(65,624),(66,624),(66,624),(66,624),(66,624),(67,624),(67,624),(67,624),(67,624),(67,624),(0,66),(68,624)]
theorem paid : PrimeHeightJob r job97 (job97.block.steps[3]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B97S3
namespace B97S4
def caps : List (ℕ × ℕ) := [(586,109),(587,110),(588,111),(590,111),(591,111),(593,111),(594,111),(595,111),(596,111),(597,112),(598,113),(600,113),(601,113),(603,113),(604,113),(605,113),(607,113),(608,113),(609,114),(610,115),(611,115),(613,115),(614,115),(615,115),(617,115),(618,115),(620,115),(621,116),(623,116),(624,116),(626,116),(627,116),(629,116),(630,116),(632,118)]
def refs : List (ℕ × ℕ) := [(62,624),(62,624),(62,624),(63,624),(63,624),(63,624),(63,624),(63,624),(63,624),(63,624),(63,624),(64,624),(64,624),(64,624),(64,624),(64,624),(64,624),(64,624),(64,624),(64,624),(65,624),(65,624),(65,624),(65,624),(65,624),(65,624),(65,624),(65,624),(66,624),(66,624),(66,624),(66,624),(66,624),(66,624),(66,624)]
theorem paid : PrimeHeightJob r job97 (job97.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B97S4
namespace B98S0
def caps : List (ℕ × ℕ) := [(574,108),(576,108),(577,109),(578,109),(580,109),(581,109),(582,109),(584,109),(585,109),(587,110),(588,111),(589,111),(591,111),(592,111),(594,111),(595,111),(596,111),(597,112),(598,113),(599,113),(601,113),(602,113),(603,113),(605,113),(606,113),(608,113),(609,114),(610,115),(612,115),(613,115),(615,115),(616,115),(618,115)]
def refs : List (ℕ × ℕ) := [(61,624),(61,624),(61,624),(62,624),(62,624),(62,624),(62,624),(62,624),(62,624),(62,624),(62,624),(63,624),(63,624),(63,624),(63,624),(63,624),(63,624),(63,624),(63,624),(64,624),(64,624),(64,624),(64,624),(64,624),(64,624),(64,624),(64,624),(64,624),(65,624),(65,624),(65,624),(65,624),(65,624)]
theorem paid : PrimeHeightJob r job98 (job98.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B98S0
namespace B99S0
def caps : List (ℕ × ℕ) := [(471,90),(480,91),(481,92),(489,93),(492,93),(493,94),(498,94),(503,94),(504,94),(505,95),(507,97),(512,97),(516,97),(520,99),(521,100)]
def refs : List (ℕ × ℕ) := [(53,624),(54,624),(54,624),(55,624),(55,624),(55,624),(56,624),(56,624),(56,624),(56,624),(56,624),(57,624),(57,624),(0,56),(0,56)]
theorem paid : PrimeHeightJob r job99 (job99.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B99S0
namespace B99S1
def caps : List (ℕ × ℕ) := [(450,86),(451,87),(462,88),(466,89),(467,89),(468,89),(469,89),(470,89),(471,90),(472,91),(473,91),(475,91),(476,91),(477,91),(478,91),(479,91),(480,91),(481,92),(482,93),(483,93),(484,93),(485,93),(487,93),(488,93),(489,93),(490,93),(491,93),(492,93),(493,94),(494,94),(495,94),(497,94),(498,94),(499,94),(500,94)]
def refs : List (ℕ × ℕ) := [(51,624),(51,624),(52,624),(53,624),(53,624),(53,624),(53,624),(53,624),(53,624),(53,624),(54,624),(54,624),(54,624),(54,624),(54,624),(54,624),(54,624),(54,624),(54,624),(55,624),(55,624),(55,624),(55,624),(55,624),(55,624),(55,624),(55,624),(55,624),(55,624),(56,624),(56,624),(56,624),(56,624),(56,624),(56,624)]
theorem paid : PrimeHeightJob r job99 (job99.block.steps[1]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B99S1
namespace B101S0
def caps : List (ℕ × ℕ) := [(347,67),(348,68),(349,68),(350,68),(351,68),(352,68),(353,68),(354,68),(355,69),(356,69),(357,69),(358,69),(359,69),(360,69),(361,69),(362,69),(363,70),(364,71),(365,71),(366,71),(367,71),(368,71),(369,71),(370,71),(371,71)]
def refs : List (ℕ × ℕ) := [(47,624),(47,624),(48,624),(48,624),(48,624),(48,624),(48,624),(48,624),(48,624),(49,624),(49,624),(49,624),(49,624),(49,624),(49,624),(49,624),(49,624),(49,624),(50,624),(50,624),(50,624),(50,624),(50,624),(50,624),(50,624)]
theorem paid : PrimeHeightJob r job101 (job101.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B101S0
namespace B101S1
def caps : List (ℕ × ℕ) := [(330,64),(336,65),(346,66),(347,67),(348,68),(354,68),(360,69),(362,69),(363,70),(366,71)]
def refs : List (ℕ × ℕ) := [(45,624),(46,624),(47,624),(47,624),(47,624),(48,624),(49,624),(49,624),(49,624),(50,624)]
theorem paid : PrimeHeightJob r job101 (job101.block.steps[1]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
end B101S1
namespace B101S2
def caps : List (ℕ × ℕ) := [(318,62),(324,63),(325,64),(326,64),(327,64),(328,64),(329,64),(330,64),(331,65),(332,65),(333,65),(334,65),(335,65),(336,65),(337,66),(338,66),(339,66),(340,66),(341,66),(342,66),(343,66),(344,66),(345,66),(346,66),(347,67),(348,68)]
def refs : List (ℕ × ℕ) := [(43,624),(44,624),(44,624),(45,624),(45,624),(45,624),(45,624),(45,624),(45,624),(46,624),(46,624),(46,624),(46,624),(46,624),(46,624),(47,624),(47,624),(47,624),(47,624),(47,624),(47,624),(47,624),(47,624),(47,624),(47,624),(47,624)]
theorem paid : PrimeHeightJob r job101 (job101.block.steps[2]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B101S2
namespace B101S3
def caps : List (ℕ × ℕ) := [(310,61),(318,62),(319,63),(322,63),(324,63),(325,64),(327,64),(330,64),(333,65),(336,65),(339,66)]
def refs : List (ℕ × ℕ) := [(42,624),(43,624),(43,624),(44,624),(44,624),(44,624),(45,624),(45,624),(46,624),(46,624),(47,624)]
theorem paid : PrimeHeightJob r job101 (job101.block.steps[3]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B101S3
namespace B101S4
def caps : List (ℕ × ℕ) := [(297,59),(304,60),(310,61),(311,62),(314,62),(316,62),(318,62),(319,63),(322,63),(324,63),(327,64),(330,64)]
def refs : List (ℕ × ℕ) := [(40,624),(41,624),(42,624),(42,624),(43,624),(43,624),(43,624),(43,624),(44,624),(44,624),(45,624),(45,624)]
theorem paid : PrimeHeightJob r job101 (job101.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B101S4
namespace B101S5
def caps : List (ℕ × ℕ) := [(296,58),(297,59),(298,60),(300,60),(303,60),(304,60),(306,61),(308,61),(310,61),(311,62),(313,62)]
def refs : List (ℕ × ℕ) := [(40,624),(40,624),(40,624),(41,624),(41,624),(41,624),(42,624),(42,624),(42,624),(42,624),(43,624)]
theorem paid : PrimeHeightJob r job101 (job101.block.steps[5]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B101S5
namespace B102S0
def caps : List (ℕ × ℕ) := [(278,56),(288,57),(294,58),(295,58),(296,58),(297,59),(298,60),(299,60),(300,60),(301,60),(302,60),(303,60),(304,60),(305,61),(306,61),(307,61),(308,61),(309,61),(310,61),(311,62),(312,62),(313,62)]
def refs : List (ℕ × ℕ) := [(38,624),(39,624),(40,624),(40,624),(40,624),(40,624),(40,624),(41,624),(41,624),(41,624),(41,624),(41,624),(41,624),(41,624),(42,624),(42,624),(42,624),(42,624),(42,624),(42,624),(43,624),(43,624)]
theorem paid : PrimeHeightJob r job102 (job102.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B102S0
namespace B102S1
def caps : List (ℕ × ℕ) := [(272,55),(278,56),(279,57),(280,57),(281,57),(282,57),(283,57),(284,57),(285,57),(286,57),(287,57),(288,57),(289,58),(290,58),(291,58),(292,58),(293,58),(294,58),(295,58),(296,58),(297,59)]
def refs : List (ℕ × ℕ) := [(37,624),(38,624),(38,624),(39,624),(39,624),(39,624),(39,624),(39,624),(39,624),(39,624),(39,624),(39,624),(39,624),(40,624),(40,624),(40,624),(40,624),(40,624),(40,624),(40,624),(40,624)]
theorem paid : PrimeHeightJob r job102 (job102.block.steps[1]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B102S1
namespace B102S2
def caps : List (ℕ × ℕ) := [(267,54),(272,55),(273,56),(274,56),(275,56),(276,56),(277,56),(278,56),(279,57),(280,57),(281,57),(282,57),(283,57),(284,57),(285,57),(286,57),(287,57),(288,57),(289,58),(290,58)]
def refs : List (ℕ × ℕ) := [(36,624),(37,624),(37,624),(38,624),(38,624),(38,624),(38,624),(38,624),(38,624),(39,624),(39,624),(39,624),(39,624),(39,624),(39,624),(39,624),(39,624),(39,624),(39,624),(40,624)]
theorem paid : PrimeHeightJob r job102 (job102.block.steps[2]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B102S2
namespace B102S3
def caps : List (ℕ × ℕ) := [(260,52),(265,53),(266,53),(267,54),(268,55),(269,55),(270,55),(271,55),(272,55),(273,56),(274,56),(275,56),(276,56),(277,56),(278,56),(279,57),(280,57),(281,57),(282,57)]
def refs : List (ℕ × ℕ) := [(35,624),(36,624),(36,624),(36,624),(36,624),(37,624),(37,624),(37,624),(37,624),(37,624),(38,624),(38,624),(38,624),(38,624),(38,624),(38,624),(39,624),(39,624),(39,624)]
theorem paid : PrimeHeightJob r job102 (job102.block.steps[3]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B102S3
namespace B102S4
def caps : List (ℕ × ℕ) := [(252,51),(255,52),(260,52),(264,53),(266,53),(267,54),(268,55)]
def refs : List (ℕ × ℕ) := [(34,624),(35,624),(35,624),(36,624),(36,624),(36,624),(36,624)]
theorem paid : PrimeHeightJob r job102 (job102.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
end B102S4
namespace B103S0
def caps : List (ℕ × ℕ) := [(241,49),(246,50),(248,51),(249,51),(250,51),(251,51),(252,51),(253,52),(254,52),(255,52),(256,52),(257,52),(258,52),(259,52),(260,52),(261,53),(262,53),(263,53),(264,53)]
def refs : List (ℕ × ℕ) := [(32,624),(33,624),(34,624),(34,624),(34,624),(34,624),(34,624),(34,624),(35,624),(35,624),(35,624),(35,624),(35,624),(35,624),(35,624),(35,624),(36,624),(36,624),(36,624)]
theorem paid : PrimeHeightJob r job103 (job103.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B103S0
namespace B103S1
def caps : List (ℕ × ℕ) := [(239,48),(240,48),(241,49),(242,50),(243,50),(244,50),(245,50),(246,50),(247,51),(248,51),(249,51),(250,51),(251,51),(252,51),(253,52),(254,52),(255,52)]
def refs : List (ℕ × ℕ) := [(32,624),(32,624),(32,624),(32,624),(33,624),(33,624),(33,624),(33,624),(33,624),(34,624),(34,624),(34,624),(34,624),(34,624),(34,624),(35,624),(35,624)]
theorem paid : PrimeHeightJob r job103 (job103.block.steps[1]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B103S1
namespace B103S2
def caps : List (ℕ × ℕ) := [(230,47),(236,48),(240,48),(241,49),(244,50),(246,50),(248,51)]
def refs : List (ℕ × ℕ) := [(31,624),(32,624),(32,624),(32,624),(33,624),(33,624),(34,624)]
theorem paid : PrimeHeightJob r job103 (job103.block.steps[2]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
end B103S2
namespace B103S3
def caps : List (ℕ × ℕ) := [(217,46),(227,47),(228,47),(229,47),(230,47),(231,48),(232,48),(233,48),(234,48),(235,48),(236,48),(237,48),(238,48),(239,48),(240,48),(241,49),(242,50)]
def refs : List (ℕ × ℕ) := [(30,624),(31,624),(31,624),(31,624),(31,624),(31,624),(32,624),(32,624),(32,624),(32,624),(32,624),(32,624),(32,624),(32,624),(32,624),(32,624),(32,624)]
theorem paid : PrimeHeightJob r job103 (job103.block.steps[3]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B103S3
namespace B103S4
def caps : List (ℕ × ℕ) := [(216,45),(217,46),(218,47),(219,47),(220,47),(221,47),(222,47),(223,47),(224,47),(225,47),(226,47),(227,47),(228,47),(229,47)]
def refs : List (ℕ × ℕ) := [(30,624),(30,624),(30,624),(31,624),(31,624),(31,624),(31,624),(31,624),(31,624),(31,624),(31,624),(31,624),(31,624),(31,624)]
theorem paid : PrimeHeightJob r job103 (job103.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B103S4
namespace B105S1
def caps : List (ℕ × ℕ) := [(176,37),(177,38),(178,38),(179,38),(180,38),(181,38),(182,38),(183,39),(184,39),(185,39),(186,39)]
def refs : List (ℕ × ℕ) := [(25,624),(25,624),(26,624),(26,624),(26,624),(26,624),(26,624),(26,624),(27,624),(27,624),(27,624)]
theorem paid : PrimeHeightJob r job105 (job105.block.steps[1]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B105S1
namespace B105S2
def caps : List (ℕ × ℕ) := [(168,36),(172,37),(173,37),(174,37),(175,37),(176,37),(177,38),(178,38),(179,38),(180,38),(181,38),(182,38)]
def refs : List (ℕ × ℕ) := [(24,624),(25,624),(25,624),(25,624),(25,624),(25,624),(25,624),(26,624),(26,624),(26,624),(26,624),(26,624)]
theorem paid : PrimeHeightJob r job105 (job105.block.steps[2]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B105S2
namespace B105S3
def caps : List (ℕ × ℕ) := [(162,35),(167,36),(168,36),(169,37),(170,37),(171,37),(172,37),(173,37),(174,37),(175,37),(176,37),(177,38)]
def refs : List (ℕ × ℕ) := [(23,624),(24,624),(24,624),(24,624),(25,624),(25,624),(25,624),(25,624),(25,624),(25,624),(25,624),(25,624)]
theorem paid : PrimeHeightJob r job105 (job105.block.steps[3]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B105S3
namespace B107S5
def caps : List (ℕ × ℕ) := [(108,24),(109,24),(110,24),(111,25),(112,25),(113,25),(114,25)]
def refs : List (ℕ × ℕ) := [(19,624),(19,624),(19,624),(19,624),(20,624),(20,624),(20,624)]
theorem paid : PrimeHeightJob r job107 (job107.block.steps[5]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B107S5
namespace B108S0
def caps : List (ℕ × ℕ) := [(108,24),(109,24),(110,24),(111,25),(112,25),(113,25)]
def refs : List (ℕ × ℕ) := [(19,624),(19,624),(19,624),(19,624),(20,624),(20,624)]
theorem paid : PrimeHeightJob r job108 (job108.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B108S0
namespace B108S1
def caps : List (ℕ × ℕ) := [(100,23),(105,24),(106,24),(107,24),(108,24),(109,24),(110,24),(111,25)]
def refs : List (ℕ × ℕ) := [(18,624),(19,624),(19,624),(19,624),(19,624),(19,624),(19,624),(19,624)]
theorem paid : PrimeHeightJob r job108 (job108.block.steps[1]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B108S1
namespace B108S2
def caps : List (ℕ × ℕ) := [(100,23),(101,24),(102,24),(103,24),(104,24),(105,24)]
def refs : List (ℕ × ℕ) := [(18,624),(18,624),(19,624),(19,624),(19,624),(19,624)]
theorem paid : PrimeHeightJob r job108 (job108.block.steps[2]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B108S2
namespace B108S3
def caps : List (ℕ × ℕ) := [(94,22),(95,23),(96,23),(97,23),(98,23),(99,23),(100,23)]
def refs : List (ℕ × ℕ) := [(17,624),(17,624),(18,624),(18,624),(18,624),(18,624),(18,624)]
theorem paid : PrimeHeightJob r job108 (job108.block.steps[3]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B108S3
namespace B108S4
def caps : List (ℕ × ℕ) := [(93,22),(94,22),(95,23),(96,23),(97,23),(98,23)]
def refs : List (ℕ × ℕ) := [(17,624),(17,624),(17,624),(18,624),(18,624),(18,624)]
theorem paid : PrimeHeightJob r job108 (job108.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B108S4
namespace B109S0
def caps : List (ℕ × ℕ) := [(91,22),(92,22),(93,22),(94,22),(95,23),(96,23)]
def refs : List (ℕ × ℕ) := [(16,624),(17,624),(17,624),(17,624),(17,624),(18,624)]
theorem paid : PrimeHeightJob r job109 (job109.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B109S0
namespace B109S1
def caps : List (ℕ × ℕ) := [(90,21),(91,22),(93,22),(94,22),(95,23)]
def refs : List (ℕ × ℕ) := [(16,624),(16,624),(17,624),(17,624),(17,624)]
theorem paid : PrimeHeightJob r job109 (job109.block.steps[1]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
end B109S1
namespace B109S2
def caps : List (ℕ × ℕ) := [(84,20),(86,21),(87,21),(88,21),(89,21),(90,21)]
def refs : List (ℕ × ℕ) := [(15,624),(16,624),(16,624),(16,624),(16,624),(16,624)]
theorem paid : PrimeHeightJob r job109 (job109.block.steps[2]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B109S2
#print axioms B109S2.paid
end ClosedCusp.Dyadic237.Wheel
