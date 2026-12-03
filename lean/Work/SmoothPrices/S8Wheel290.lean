import Caps67u1
import RowWheel
import S8.RealRows.ActualS8Row290
import S8.RealRows.Wheel290At0
import S8.RealRows.Wheel290At12
namespace ClosedCusp.Condensed290.W24
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row290
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ142K0 : List (ℕ×ℕ) := [(860,156),(866,157),(872,158),(886,160),(900,162),(912,165),(932,167),(960,171),(990,176),(1016,181),(1046,186),(1080,191),(1122,198),(1164,205),(1212,213),(1218,214)]
theorem paidJ142K0 : PrimeHeightJob row job142 (job142.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K0
def capsJ142K1 : List (ℕ×ℕ) := [(708,130),(714,131),(720,132),(726,133),(732,134),(738,135),(744,136),(756,138),(768,140),(776,142),(792,144),(810,147),(818,150),(828,151),(842,153),(860,156),(876,159),(900,162),(932,167),(968,173),(1008,179),(1050,187),(1098,194),(1148,203),(1212,213)]
theorem paidJ142K1 : PrimeHeightJob row job142 (job142.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K1
def capsJ143K0 : List (ℕ×ℕ) := [(586,109),(594,110),(596,111),(600,112),(608,113),(612,114),(620,115),(630,116),(642,118),(650,120),(660,122),(672,124),(680,126),(692,128),(708,130),(726,133),(744,136),(768,140),(792,144),(816,149),(842,153),(872,158),(908,164),(960,171),(980,175)]
theorem paidJ143K0 : PrimeHeightJob row job143 (job143.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K0
def capsJ143K1 : List (ℕ×ℕ) := [(576,108),(586,109),(596,111),(608,113),(620,115),(634,117),(650,120),(662,123),(678,125),(692,128),(714,131),(738,135),(762,139),(792,144),(810,147)]
theorem paidJ143K1 : PrimeHeightJob row job143 (job143.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K1
def capsJ144K0 : List (ℕ×ℕ) := [(470,89),(476,90),(480,91),(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(564,106),(576,108),(596,111),(612,114),(642,118),(662,123),(686,127),(720,132),(756,138),(788,143)]
theorem paidJ144K0 : PrimeHeightJob row job144 (job144.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K0
def capsJ145K0 : List (ℕ×ℕ) := [(410,78),(420,79),(426,81),(432,82),(440,84),(446,85),(450,86),(452,87),(462,88),(476,90),(482,92),(492,93),(506,95),(518,98),(534,100),(554,104),(566,107),(594,110),(620,115),(634,117)]
theorem paidJ145K0 : PrimeHeightJob row job145 (job145.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ145K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ145K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl .leaf
    job145 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ145K0
def capsJ145K1 : List (ℕ×ℕ) := [(380,73),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99),(543,102)]
theorem paidJ145K1 : PrimeHeightJob row job145 (job145.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ145K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ145K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl .leaf
    job145 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ145K1
def capsJ146K0 : List (ℕ×ℕ) := [(310,61),(318,62),(324,63),(330,64),(346,66),(362,69),(378,72),(392,75),(410,78),(432,82),(450,86),(476,90),(506,95),(510,96)]
theorem paidJ146K0 : PrimeHeightJob row job146 (job146.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ146K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ146K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl .leaf
    job146 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ146K0
def capsJ147K0 : List (ℕ×ℕ) := [(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(366,70),(392,75),(410,78)]
theorem paidJ147K0 : PrimeHeightJob row job147 (job147.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ147K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ147K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl .leaf
    job147 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ147K0
def capsJ147K1 : List (ℕ×ℕ) := [(252,51),(260,52),(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(366,70)]
theorem paidJ147K1 : PrimeHeightJob row job147 (job147.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ147K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ147K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl .leaf
    job147 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ147K1
def capsJ148K0 : List (ℕ×ℕ) := [(210,43),(216,45),(218,46),(230,47),(242,49),(260,52),(278,56),(300,59),(329,64)]
theorem paidJ148K0 : PrimeHeightJob row job148 (job148.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ148K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ148K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl .leaf
    job148 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ148K0
def capsJ149K0 : List (ℕ×ℕ) := [(196,41),(200,42),(210,43),(216,45),(230,47),(246,50),(265,53)]
theorem paidJ149K0 : PrimeHeightJob row job149 (job149.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ149K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ149K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl .leaf
    job149 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ149K0
end ClosedCusp.Condensed290.W24

namespace ClosedCusp.Condensed290.W36
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row290
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ149K1 : List (ℕ×ℕ) := [(168,36),(176,37),(182,38),(188,40),(196,41),(210,43),(218,46),(240,48),(245,50)]
theorem paidJ149K1 : PrimeHeightJob row job149 (job149.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ149K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ149K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl .leaf
    job149 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ149K1
def capsJ150K0 : List (ℕ×ℕ) := [(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(196,41),(210,43),(214,45)]
theorem paidJ150K0 : PrimeHeightJob row job150 (job150.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ150K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ150K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl .leaf
    job150 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ150K0
def capsJ151K0 : List (ℕ×ℕ) := [(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(171,37)]
theorem paidJ151K0 : PrimeHeightJob row job151 (job151.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ151K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ151K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl .leaf
    job151 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ151K0
def capsJ151K1 : List (ℕ×ℕ) := [(110,24),(114,25),(120,26),(126,27),(130,28),(136,29),(146,31),(156,33),(162,35),(166,36)]
theorem paidJ151K1 : PrimeHeightJob row job151 (job151.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ151K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ151K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl .leaf
    job151 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ151K1
def capsJ152K0 : List (ℕ×ℕ) := [(90,21),(94,22),(100,23),(110,24),(120,26),(136,29),(138,30)]
theorem paidJ152K0 : PrimeHeightJob row job152 (job152.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ152K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ152K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl .leaf
    job152 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ152K0
def capsJ153K0 : List (ℕ×ℕ) := [(90,21),(94,22),(100,23),(110,24),(112,25)]
theorem paidJ153K0 : PrimeHeightJob row job153 (job153.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ153K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ153K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 306 rfl .leaf
    job153 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ153K0
end ClosedCusp.Condensed290.W36

