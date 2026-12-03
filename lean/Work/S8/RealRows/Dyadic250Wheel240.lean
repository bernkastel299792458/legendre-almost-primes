import S8.RealRows.Dyadic250Plan
import S8.SumWheel293
namespace ClosedCusp.Dyadic250.Wheel
open LegendreP2.Skeleton LegendreP2.Proofs
set_option maxRecDepth 380000
set_option maxHeartbeats 0
namespace B134S4
def caps : List (ℕ × ℕ) := [(561,106),(562,107),(576,108),(578,109),(585,109),(586,109),(587,110),(592,111),(596,111),(597,112),(599,113),(606,113),(608,113),(609,114),(614,115),(620,115),(621,116),(628,116)]
def refs : List (ℕ × ℕ) := [(60,624),(0,59),(61,624),(62,624),(62,624),(62,624),(62,624),(63,624),(63,624),(63,624),(64,624),(64,624),(64,624),(64,624),(65,624),(65,624),(65,624),(66,624)]
theorem paid : PrimeHeightJob r job134 (job134.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B134S4
namespace B135S0
def caps : List (ℕ × ℕ) := [(548,104),(560,105),(561,106),(562,107),(564,108),(567,108),(571,108),(574,108),(576,108),(577,109),(581,109),(584,109),(586,109),(587,110),(588,111),(591,111),(595,111),(596,111),(597,112),(598,113),(602,113),(605,113),(608,113),(609,114),(612,115)]
def refs : List (ℕ × ℕ) := [(59,624),(60,624),(60,624),(0,59),(1,59),(61,624),(61,624),(61,624),(61,624),(61,624),(62,624),(62,624),(62,624),(62,624),(62,624),(63,624),(63,624),(63,624),(63,624),(63,624),(64,624),(64,624),(64,624),(64,624),(65,624)]
theorem paid : PrimeHeightJob r job135 (job135.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B135S0
namespace B135S3
def caps : List (ℕ × ℕ) := [(501,94),(502,94),(503,94),(505,95),(506,96),(508,97),(509,97),(511,97),(512,97),(514,97),(515,97),(516,97),(517,98),(518,99),(520,99),(521,100),(523,100),(524,100),(526,100),(527,100),(529,100),(530,100),(532,100),(533,100),(534,100),(535,101),(537,102),(538,102),(540,102),(541,102),(543,102),(544,102),(546,102),(548,104)]
def refs : List (ℕ × ℕ) := [(56,624),(56,624),(56,624),(56,624),(56,624),(57,624),(57,624),(57,624),(57,624),(57,624),(57,624),(57,624),(57,624),(0,56),(0,56),(0,56),(1,56),(1,56),(58,624),(58,624),(58,624),(58,624),(58,624),(58,624),(58,624),(58,624),(59,624),(59,624),(59,624),(59,624),(59,624),(59,624),(59,624),(59,624)]
theorem paid : PrimeHeightJob r job135 (job135.block.steps[3]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B135S3
namespace B135S4
def caps : List (ℕ × ℕ) := [(471,90),(480,91),(481,92),(492,93),(497,94),(504,94),(505,95),(506,96),(509,97),(516,97),(520,99),(521,100),(533,100)]
def refs : List (ℕ × ℕ) := [(53,624),(54,624),(54,624),(55,624),(56,624),(56,624),(56,624),(56,624),(57,624),(57,624),(0,56),(0,56),(58,624)]
theorem paid : PrimeHeightJob r job135 (job135.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
end B135S4
namespace B136S0
def caps : List (ℕ × ℕ) := [(468,89),(470,89),(471,90),(472,91),(474,91),(475,91),(476,91),(478,91),(479,91),(480,91),(481,92),(482,93),(483,93),(485,93),(486,93),(487,93),(489,93),(490,93),(492,93),(493,94),(494,94),(496,94),(497,94),(499,94),(500,94),(502,94),(503,94),(504,94),(505,95),(506,96),(507,97),(509,97),(510,97),(512,97)]
def refs : List (ℕ × ℕ) := [(53,624),(53,624),(53,624),(53,624),(54,624),(54,624),(54,624),(54,624),(54,624),(54,624),(54,624),(54,624),(55,624),(55,624),(55,624),(55,624),(55,624),(55,624),(55,624),(55,624),(56,624),(56,624),(56,624),(56,624),(56,624),(56,624),(56,624),(56,624),(56,624),(56,624),(56,624),(57,624),(57,624),(57,624)]
theorem paid : PrimeHeightJob r job136 (job136.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B136S0
namespace B136S1
def caps : List (ℕ × ℕ) := [(450,86),(451,87),(461,88),(462,88),(463,89),(464,89),(465,89),(467,89),(468,89),(469,89),(470,89),(471,90),(472,91),(473,91),(475,91),(476,91),(478,91),(479,91),(480,91),(481,92),(482,93),(483,93),(484,93),(486,93),(487,93),(489,93),(490,93),(491,93),(492,93),(493,94),(494,94),(496,94),(497,94),(499,94),(500,94),(501,94),(503,94),(504,94)]
def refs : List (ℕ × ℕ) := [(51,624),(51,624),(52,624),(52,624),(52,624),(53,624),(53,624),(53,624),(53,624),(53,624),(53,624),(53,624),(53,624),(54,624),(54,624),(54,624),(54,624),(54,624),(54,624),(54,624),(54,624),(55,624),(55,624),(55,624),(55,624),(55,624),(55,624),(55,624),(55,624),(55,624),(56,624),(56,624),(56,624),(56,624),(56,624),(56,624),(56,624),(56,624)]
theorem paid : PrimeHeightJob r job136 (job136.block.steps[1]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B136S1
namespace B137S4
def caps : List (ℕ × ℕ) := [(330,64),(334,65),(335,65),(336,65),(337,66),(338,66),(339,66),(340,66),(341,66),(342,66),(343,66),(344,66),(345,66),(346,66),(347,67),(348,68),(349,68),(350,68),(351,68),(352,68),(353,68),(354,68),(355,69),(356,69),(357,69),(358,69),(359,69),(360,69),(361,69),(362,69),(363,70)]
def refs : List (ℕ × ℕ) := [(45,624),(46,624),(46,624),(46,624),(46,624),(47,624),(47,624),(47,624),(47,624),(47,624),(47,624),(47,624),(47,624),(47,624),(47,624),(47,624),(48,624),(48,624),(48,624),(48,624),(48,624),(48,624),(48,624),(49,624),(49,624),(49,624),(49,624),(49,624),(49,624),(49,624),(49,624)]
theorem paid : PrimeHeightJob r job137 (job137.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B137S4
namespace B138S0
def caps : List (ℕ × ℕ) := [(318,62),(324,63),(330,64),(331,65),(333,65),(335,65),(336,65),(337,66),(339,66),(340,66),(342,66),(344,66),(346,66),(347,67),(348,68),(350,68),(352,68),(353,68),(354,68),(355,69),(357,69)]
def refs : List (ℕ × ℕ) := [(43,624),(44,624),(45,624),(45,624),(46,624),(46,624),(46,624),(46,624),(47,624),(47,624),(47,624),(47,624),(47,624),(47,624),(47,624),(48,624),(48,624),(48,624),(48,624),(48,624),(49,624)]
theorem paid : PrimeHeightJob r job138 (job138.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B138S0
namespace B138S1
def caps : List (ℕ × ℕ) := [(310,61),(316,62),(317,62),(318,62),(319,63),(320,63),(321,63),(322,63),(323,63),(324,63),(325,64),(326,64),(327,64),(328,64),(329,64),(330,64),(331,65),(332,65),(333,65),(334,65),(335,65),(336,65),(337,66),(338,66),(339,66),(340,66),(341,66),(342,66),(343,66)]
def refs : List (ℕ × ℕ) := [(42,624),(43,624),(43,624),(43,624),(43,624),(44,624),(44,624),(44,624),(44,624),(44,624),(44,624),(45,624),(45,624),(45,624),(45,624),(45,624),(45,624),(46,624),(46,624),(46,624),(46,624),(46,624),(46,624),(47,624),(47,624),(47,624),(47,624),(47,624),(47,624)]
theorem paid : PrimeHeightJob r job138 (job138.block.steps[1]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B138S1
namespace B138S2
def caps : List (ℕ × ℕ) := [(304,60),(308,61),(309,61),(310,61),(311,62),(312,62),(313,62),(314,62),(315,62),(316,62),(317,62),(318,62),(319,63),(320,63),(321,63),(322,63),(323,63),(324,63),(325,64),(326,64),(327,64),(328,64),(329,64),(330,64),(331,65),(332,65),(333,65),(334,65)]
def refs : List (ℕ × ℕ) := [(41,624),(42,624),(42,624),(42,624),(42,624),(43,624),(43,624),(43,624),(43,624),(43,624),(43,624),(43,624),(43,624),(44,624),(44,624),(44,624),(44,624),(44,624),(44,624),(45,624),(45,624),(45,624),(45,624),(45,624),(45,624),(46,624),(46,624),(46,624)]
theorem paid : PrimeHeightJob r job138 (job138.block.steps[2]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B138S2
namespace B138S3
def caps : List (ℕ × ℕ) := [(288,57),(296,58),(297,59),(300,60),(302,60),(303,60),(304,60),(305,61),(307,61),(308,61),(310,61),(311,62),(313,62),(315,62),(316,62),(318,62),(320,63),(321,63),(323,63),(324,63),(325,64)]
def refs : List (ℕ × ℕ) := [(39,624),(40,624),(40,624),(41,624),(41,624),(41,624),(41,624),(41,624),(42,624),(42,624),(42,624),(42,624),(43,624),(43,624),(43,624),(43,624),(44,624),(44,624),(44,624),(44,624),(44,624)]
theorem paid : PrimeHeightJob r job138 (job138.block.steps[3]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B138S3
namespace B138S4
def caps : List (ℕ × ℕ) := [(278,56),(284,57),(286,57),(287,57),(288,57),(289,58),(290,58),(292,58),(293,58),(295,58),(296,58),(297,59),(298,60),(300,60),(301,60),(303,60),(304,60),(306,61),(307,61)]
def refs : List (ℕ × ℕ) := [(38,624),(39,624),(39,624),(39,624),(39,624),(39,624),(40,624),(40,624),(40,624),(40,624),(40,624),(40,624),(40,624),(41,624),(41,624),(41,624),(41,624),(42,624),(42,624)]
theorem paid : PrimeHeightJob r job138 (job138.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B138S4
namespace B139S0
def caps : List (ℕ × ℕ) := [(272,55),(275,56),(276,56),(277,56),(278,56),(279,57),(280,57),(281,57),(282,57),(283,57),(284,57),(285,57),(286,57),(287,57),(288,57),(289,58),(290,58),(291,58),(292,58),(293,58),(294,58),(295,58),(296,58),(297,59),(298,60),(299,60)]
def refs : List (ℕ × ℕ) := [(37,624),(38,624),(38,624),(38,624),(38,624),(38,624),(39,624),(39,624),(39,624),(39,624),(39,624),(39,624),(39,624),(39,624),(39,624),(39,624),(40,624),(40,624),(40,624),(40,624),(40,624),(40,624),(40,624),(40,624),(40,624),(41,624)]
theorem paid : PrimeHeightJob r job139 (job139.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B139S0
namespace B139S1
def caps : List (ℕ × ℕ) := [(267,54),(269,55),(271,55),(272,55),(274,56),(275,56),(276,56),(278,56),(279,57),(281,57),(282,57),(284,57),(285,57),(287,57),(288,57),(290,58),(291,58)]
def refs : List (ℕ × ℕ) := [(36,624),(37,624),(37,624),(37,624),(38,624),(38,624),(38,624),(38,624),(38,624),(39,624),(39,624),(39,624),(39,624),(39,624),(39,624),(40,624),(40,624)]
theorem paid : PrimeHeightJob r job139 (job139.block.steps[1]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B139S1
namespace B139S2
def caps : List (ℕ × ℕ) := [(260,52),(261,53),(262,53),(263,53),(264,53),(265,53),(266,53),(267,54),(268,55),(269,55),(270,55),(271,55),(272,55),(273,56),(274,56),(275,56),(276,56),(277,56),(278,56),(279,57),(280,57),(281,57),(282,57),(283,57)]
def refs : List (ℕ × ℕ) := [(35,624),(35,624),(36,624),(36,624),(36,624),(36,624),(36,624),(36,624),(36,624),(37,624),(37,624),(37,624),(37,624),(37,624),(38,624),(38,624),(38,624),(38,624),(38,624),(38,624),(39,624),(39,624),(39,624),(39,624)]
theorem paid : PrimeHeightJob r job139 (job139.block.steps[2]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B139S2
namespace B139S3
def caps : List (ℕ × ℕ) := [(246,50),(252,51),(259,52),(260,52),(264,53),(266,53),(267,54),(270,55),(272,55),(275,56)]
def refs : List (ℕ × ℕ) := [(33,624),(34,624),(35,624),(35,624),(36,624),(36,624),(36,624),(37,624),(37,624),(38,624)]
theorem paid : PrimeHeightJob r job139 (job139.block.steps[3]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
end B139S3
namespace B139S4
def caps : List (ℕ × ℕ) := [(240,48),(241,49),(243,50),(245,50),(246,50),(248,51),(250,51),(252,51),(253,52),(256,52),(258,52),(260,52),(261,53)]
def refs : List (ℕ × ℕ) := [(32,624),(32,624),(33,624),(33,624),(33,624),(34,624),(34,624),(34,624),(34,624),(35,624),(35,624),(35,624),(35,624)]
theorem paid : PrimeHeightJob r job139 (job139.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B139S4
namespace B140S0
def caps : List (ℕ × ℕ) := [(230,47),(235,48),(240,48),(241,49),(245,50),(246,50),(249,51)]
def refs : List (ℕ × ℕ) := [(31,624),(32,624),(32,624),(32,624),(33,624),(33,624),(34,624)]
theorem paid : PrimeHeightJob r job140 (job140.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
end B140S0
namespace B140S1
def caps : List (ℕ × ℕ) := [(228,47),(229,47),(230,47),(231,48),(232,48),(233,48),(234,48),(235,48),(236,48),(237,48),(238,48),(239,48),(240,48),(241,49),(242,50),(243,50),(244,50),(245,50),(246,50),(247,51)]
def refs : List (ℕ × ℕ) := [(31,624),(31,624),(31,624),(31,624),(32,624),(32,624),(32,624),(32,624),(32,624),(32,624),(32,624),(32,624),(32,624),(32,624),(32,624),(33,624),(33,624),(33,624),(33,624),(33,624)]
theorem paid : PrimeHeightJob r job140 (job140.block.steps[1]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B140S1
namespace B140S2
def caps : List (ℕ × ℕ) := [(217,46),(224,47),(226,47),(228,47),(230,47),(231,48),(233,48),(235,48),(238,48),(240,48)]
def refs : List (ℕ × ℕ) := [(30,624),(31,624),(31,624),(31,624),(31,624),(31,624),(32,624),(32,624),(32,624),(32,624)]
theorem paid : PrimeHeightJob r job140 (job140.block.steps[2]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B140S2
namespace B141S3
def caps : List (ℕ × ℕ) := [(168,36),(176,37),(177,38),(181,38),(182,38),(184,39),(186,39),(187,40),(188,41)]
def refs : List (ℕ × ℕ) := [(24,624),(25,624),(25,624),(26,624),(26,624),(27,624),(27,624),(27,624),(27,624)]
theorem paid : PrimeHeightJob r job141 (job141.block.steps[3]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
end B141S3
namespace B141S4
def caps : List (ℕ × ℕ) := [(162,35),(165,36),(166,36),(167,36),(168,36),(169,37),(170,37),(171,37),(172,37),(173,37),(174,37),(175,37),(176,37),(177,38),(178,38)]
def refs : List (ℕ × ℕ) := [(23,624),(24,624),(24,624),(24,624),(24,624),(24,624),(25,624),(25,624),(25,624),(25,624),(25,624),(25,624),(25,624),(25,624),(26,624)]
theorem paid : PrimeHeightJob r job141 (job141.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B141S4
namespace B142S0
def caps : List (ℕ × ℕ) := [(162,35),(163,36),(164,36),(165,36),(166,36),(167,36),(168,36),(169,37),(170,37),(171,37),(172,37),(173,37),(174,37)]
def refs : List (ℕ × ℕ) := [(23,624),(23,624),(24,624),(24,624),(24,624),(24,624),(24,624),(24,624),(25,624),(25,624),(25,624),(25,624),(25,624)]
theorem paid : PrimeHeightJob r job142 (job142.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B142S0
namespace B142S1
def caps : List (ℕ × ℕ) := [(161,35),(162,35),(163,36),(164,36),(165,36),(166,36),(167,36),(168,36),(169,37),(170,37),(171,37),(172,37),(173,37)]
def refs : List (ℕ × ℕ) := [(23,624),(23,624),(23,624),(24,624),(24,624),(24,624),(24,624),(24,624),(24,624),(25,624),(25,624),(25,624),(25,624)]
theorem paid : PrimeHeightJob r job142 (job142.block.steps[1]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B142S1
namespace B144S0
def caps : List (ℕ × ℕ) := [(114,25),(115,26),(116,26),(117,26),(118,26),(119,26),(120,26),(121,27),(122,27)]
def refs : List (ℕ × ℕ) := [(20,624),(20,624),(21,624),(21,624),(21,624),(21,624),(21,624),(21,624),(22,624)]
theorem paid : PrimeHeightJob r job144 (job144.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B144S0
namespace B144S2
def caps : List (ℕ × ℕ) := [(107,24),(108,24),(109,24),(110,24),(111,25),(112,25),(113,25),(114,25)]
def refs : List (ℕ × ℕ) := [(19,624),(19,624),(19,624),(19,624),(19,624),(20,624),(20,624),(20,624)]
theorem paid : PrimeHeightJob r job144 (job144.block.steps[2]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B144S2
namespace B144S3
def caps : List (ℕ × ℕ) := [(100,23),(102,24),(103,24),(104,24),(105,24),(106,24),(107,24),(108,24)]
def refs : List (ℕ × ℕ) := [(18,624),(19,624),(19,624),(19,624),(19,624),(19,624),(19,624),(19,624)]
theorem paid : PrimeHeightJob r job144 (job144.block.steps[3]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B144S3
namespace B144S4
def caps : List (ℕ × ℕ) := [(99,23),(100,23),(101,24),(102,24),(103,24),(104,24),(105,24)]
def refs : List (ℕ × ℕ) := [(18,624),(18,624),(18,624),(19,624),(19,624),(19,624),(19,624)]
theorem paid : PrimeHeightJob r job144 (job144.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B144S4
namespace B144S5
def caps : List (ℕ × ℕ) := [(96,23),(97,23),(98,23),(99,23),(100,23),(101,24),(102,24),(103,24)]
def refs : List (ℕ × ℕ) := [(18,624),(18,624),(18,624),(18,624),(18,624),(18,624),(19,624),(19,624)]
theorem paid : PrimeHeightJob r job144 (job144.block.steps[5]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B144S5
namespace B145S0
def caps : List (ℕ × ℕ) := [(94,22),(96,23),(97,23),(98,23),(99,23),(100,23),(101,24),(102,24)]
def refs : List (ℕ × ℕ) := [(17,624),(18,624),(18,624),(18,624),(18,624),(18,624),(18,624),(19,624)]
theorem paid : PrimeHeightJob r job145 (job145.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B145S0
namespace B145S1
def caps : List (ℕ × ℕ) := [(90,21),(93,22),(94,22),(96,23),(97,23)]
def refs : List (ℕ × ℕ) := [(16,624),(17,624),(17,624),(18,624),(18,624)]
theorem paid : PrimeHeightJob r job145 (job145.block.steps[1]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
end B145S1
namespace B145S2
def caps : List (ℕ × ℕ) := [(84,20),(87,21),(88,21),(89,21),(90,21),(91,22),(92,22)]
def refs : List (ℕ × ℕ) := [(15,624),(16,624),(16,624),(16,624),(16,624),(16,624),(17,624)]
theorem paid : PrimeHeightJob r job145 (job145.block.steps[2]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B145S2
namespace B145S3
def caps : List (ℕ × ℕ) := [(84,20),(85,21),(86,21),(87,21),(88,21),(89,21)]
def refs : List (ℕ × ℕ) := [(15,624),(15,624),(16,624),(16,624),(16,624),(16,624)]
theorem paid : PrimeHeightJob r job145 (job145.block.steps[3]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B145S3
namespace B145S4
def caps : List (ℕ × ℕ) := [(82,20),(83,20),(84,20),(85,21),(86,21),(87,21)]
def refs : List (ℕ × ℕ) := [(15,624),(15,624),(15,624),(15,624),(16,624),(16,624)]
theorem paid : PrimeHeightJob r job145 (job145.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B145S4
namespace B146S4
def caps : List (ℕ × ℕ) := [(70,17),(71,18),(72,18),(73,18),(74,18)]
def refs : List (ℕ × ℕ) := [(12,624),(12,624),(13,624),(13,624),(13,624)]
theorem paid : PrimeHeightJob r job146 (job146.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B146S4
namespace B147S2
def caps : List (ℕ × ℕ) := [(63,16),(64,16),(65,16),(66,16)]
def refs : List (ℕ × ℕ) := [(11,624),(11,624),(11,624),(11,624)]
theorem paid : PrimeHeightJob r job147 (job147.block.steps[2]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B147S2
namespace B147S3
def caps : List (ℕ × ℕ) := [(60,15),(61,16),(62,16),(63,16),(64,16)]
def refs : List (ℕ × ℕ) := [(10,624),(10,624),(11,624),(11,624),(11,624)]
theorem paid : PrimeHeightJob r job147 (job147.block.steps[3]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B147S3
namespace B148S0
def caps : List (ℕ × ℕ) := [(56,14),(57,15),(58,15),(59,15),(60,15)]
def refs : List (ℕ × ℕ) := [(9,624),(9,624),(10,624),(10,624),(10,624)]
theorem paid : PrimeHeightJob r job148 (job148.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B148S0
namespace B148S2
def caps : List (ℕ × ℕ) := [(53,14),(54,14),(55,14),(56,14)]
def refs : List (ℕ × ℕ) := [(9,624),(9,624),(9,624),(9,624)]
theorem paid : PrimeHeightJob r job148 (job148.block.steps[2]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B148S2
namespace B148S5
def caps : List (ℕ × ℕ) := [(48,12),(49,13),(50,13)]
def refs : List (ℕ × ℕ) := [(7,624),(7,624),(8,624)]
theorem paid : PrimeHeightJob r job148 (job148.block.steps[5]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B148S5
#print axioms B148S5.paid
end ClosedCusp.Dyadic250.Wheel
