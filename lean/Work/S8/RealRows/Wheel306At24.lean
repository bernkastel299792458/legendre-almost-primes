import RowWheel
import S8.RealRows.ActualS8Row306
import Caps67u1
namespace ClosedCusp.HighWheel.Wheel306At24
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row306
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ146K1 : List (ℕ×ℕ) := [(800,145),(810,147),(816,149),(818,150),(828,151),(842,153),(852,155),(866,157),(886,160),(902,163),(930,166),(960,171),(994,177),(1022,183),(1056,188),(1106,195),(1152,204),(1190,209)]
theorem paidJ146K1 : PrimeHeightJob row job146 (job146.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ146K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ146K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl .leaf
    job146 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ146K1
def capsJ147K0 : List (ℕ×ℕ) := [(642,118),(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(756,138),(770,141),(792,144),(812,148),(838,152),(860,156),(890,161),(930,166),(976,174),(1020,182),(1080,191),(1136,202),(1164,205)]
theorem paidJ147K0 : PrimeHeightJob row job147 (job147.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ147K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ147K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl .leaf
    job147 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ147K0
def capsJ148K0 : List (ℕ×ℕ) := [(552,103),(560,105),(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(788,143),(818,150),(860,156),(908,164),(923,166)]
theorem paidJ148K0 : PrimeHeightJob row job148 (job148.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ148K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ148K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl .leaf
    job148 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ148K0
def capsJ148K1 : List (ℕ×ℕ) := [(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(784,143)]
theorem paidJ148K1 : PrimeHeightJob row job148 (job148.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ148K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ148K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl .leaf
    job148 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ148K1
def capsJ149K0 : List (ℕ×ℕ) := [(420,79),(426,81),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(594,110),(620,115),(650,120),(680,126),(720,132),(732,134)]
theorem paidJ149K0 : PrimeHeightJob row job149 (job149.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ149K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ149K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl .leaf
    job149 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ149K0
def capsJ150K0 : List (ℕ×ℕ) := [(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99),(546,102),(566,107),(579,109)]
theorem paidJ150K0 : PrimeHeightJob row job150 (job150.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ150K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ150K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl .leaf
    job150 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ150K0
def capsJ150K1 : List (ℕ×ℕ) := [(330,64),(336,65),(346,66),(354,68),(362,69),(372,71),(380,73),(390,74),(396,76),(410,78),(422,80),(438,83),(450,86),(462,88),(480,91),(504,94),(514,97)]
theorem paidJ150K1 : PrimeHeightJob row job150 (job150.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ150K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ150K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl .leaf
    job150 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ150K1
def capsJ151K0 : List (ℕ×ℕ) := [(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(372,71),(396,76),(426,81),(452,87),(462,88)]
theorem paidJ151K0 : PrimeHeightJob row job151 (job151.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ151K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ151K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl .leaf
    job151 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ151K0
def capsJ152K0 : List (ℕ×ℕ) := [(246,50),(252,51),(260,52),(266,53),(272,55),(278,56),(288,57),(300,59),(318,62),(336,65),(362,69),(363,70)]
theorem paidJ152K0 : PrimeHeightJob row job152 (job152.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ152K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ152K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl .leaf
    job152 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ152K0
def capsJ152K1 : List (ℕ×ℕ) := [(216,45),(218,46),(230,47),(242,49),(260,52),(278,56),(300,59),(330,64),(335,65)]
theorem paidJ152K1 : PrimeHeightJob row job152 (job152.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ152K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ152K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl .leaf
    job152 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ152K1
def capsJ153K0 : List (ℕ×ℕ) := [(176,37),(182,38),(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(230,47),(246,50),(266,53),(288,57)]
theorem paidJ153K0 : PrimeHeightJob row job153 (job153.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ153K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ153K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl .leaf
    job153 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ153K0
def capsJ154K0 : List (ℕ×ℕ) := [(168,36),(176,37),(182,38),(188,40),(196,41),(210,43),(218,46),(230,47)]
theorem paidJ154K0 : PrimeHeightJob row job154 (job154.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ154K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ154K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl .leaf
    job154 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ154K0
end ClosedCusp.HighWheel.Wheel306At24
