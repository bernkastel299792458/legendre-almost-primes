import HeightSplit
namespace ClosedCusp.Height226
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
def extra94_0 := job226_94.block.steps[0]
private theorem extra94_0_paid : PrimeHeightJob Block16.row job226_94 extra94_0 :=
  (join_halves _ job226_94 extra94_0 (pay_profile job226_94 (lowerHalf extra94_0) rfl (by decide +kernel) (by decide +kernel)) (pay_profile job226_94 (upperHalf extra94_0) rfl (by decide +kernel) (by decide +kernel)))
def extra94_3 := job226_94.block.steps[3]
private theorem extra94_3_paid : PrimeHeightJob Block16.row job226_94 extra94_3 :=
  (join_halves _ job226_94 extra94_3 (pay_profile job226_94 (lowerHalf extra94_3) rfl (by decide +kernel) (by decide +kernel)) (pay_profile job226_94 (upperHalf extra94_3) rfl (by decide +kernel) (by decide +kernel)))
def extra95_4 := job226_95.block.steps[4]
private theorem extra95_4_paid : PrimeHeightJob Block16.row job226_95 extra95_4 :=
  (join_halves _ job226_95 extra95_4 (pay_profile job226_95 (lowerHalf extra95_4) rfl (by decide +kernel) (by decide +kernel)) (pay_profile job226_95 (upperHalf extra95_4) rfl (by decide +kernel) (by decide +kernel)))
def extra96_3 := job226_96.block.steps[3]
private theorem extra96_3_paid : PrimeHeightJob Block16.row job226_96 extra96_3 :=
  (join_halves _ job226_96 extra96_3 (pay_profile job226_96 (lowerHalf extra96_3) rfl (by decide +kernel) (by decide +kernel)) (pay_profile job226_96 (upperHalf extra96_3) rfl (by decide +kernel) (by decide +kernel)))
def extra97_1 := job226_97.block.steps[1]
private theorem extra97_1_paid : PrimeHeightJob Block16.row job226_97 extra97_1 :=
  (join_halves _ job226_97 extra97_1 (pay_profile job226_97 (lowerHalf extra97_1) rfl (by decide +kernel) (by decide +kernel)) (pay_profile job226_97 (upperHalf extra97_1) rfl (by decide +kernel) (by decide +kernel)))
def extra99_5 := job226_99.block.steps[5]
private theorem extra99_5_paid : PrimeHeightJob Block16.row job226_99 extra99_5 :=
  (join_halves _ job226_99 extra99_5 (pay_profile job226_99 (lowerHalf extra99_5) rfl (by decide +kernel) (by decide +kernel)) (pay_profile job226_99 (upperHalf extra99_5) rfl (by decide +kernel) (by decide +kernel)))
def extra100_0 := job226_100.block.steps[0]
private theorem extra100_0_paid : PrimeHeightJob Block16.row job226_100 extra100_0 :=
  (join_halves _ job226_100 extra100_0 (pay_profile job226_100 (lowerHalf extra100_0) rfl (by decide +kernel) (by decide +kernel)) (pay_profile job226_100 (upperHalf extra100_0) rfl (by decide +kernel) (by decide +kernel)))
def extra101_2 := job226_101.block.steps[2]
private theorem extra101_2_paid : PrimeHeightJob Block16.row job226_101 extra101_2 :=
  (join_halves _ job226_101 extra101_2 (pay_profile job226_101 (lowerHalf extra101_2) rfl (by decide +kernel) (by decide +kernel)) (pay_profile job226_101 (upperHalf extra101_2) rfl (by decide +kernel) (by decide +kernel)))
def extra102_5 := job226_102.block.steps[5]
private theorem extra102_5_paid : PrimeHeightJob Block16.row job226_102 extra102_5 :=
  (join_halves _ job226_102 extra102_5 (pay_profile job226_102 (lowerHalf extra102_5) rfl (by decide +kernel) (by decide +kernel)) (pay_profile job226_102 (upperHalf extra102_5) rfl (by decide +kernel) (by decide +kernel)))
def extra103_0 := job226_103.block.steps[0]
private theorem extra103_0_paid : PrimeHeightJob Block16.row job226_103 extra103_0 :=
  (join_halves _ job226_103 extra103_0 (pay_profile job226_103 (lowerHalf extra103_0) rfl (by decide +kernel) (by decide +kernel)) (pay_profile job226_103 (upperHalf extra103_0) rfl (by decide +kernel) (by decide +kernel)))
def extra103_1 := job226_103.block.steps[1]
private theorem extra103_1_paid : PrimeHeightJob Block16.row job226_103 extra103_1 :=
  (join_halves _ job226_103 extra103_1 (join_halves _ job226_103 (lowerHalf extra103_1) (join_halves _ job226_103 (lowerHalf (lowerHalf extra103_1)) (pay_profile job226_103 (lowerHalf (lowerHalf (lowerHalf extra103_1))) rfl (by decide +kernel) (by decide +kernel)) (pay_profile job226_103 (upperHalf (lowerHalf (lowerHalf extra103_1))) rfl (by decide +kernel) (by decide +kernel))) (pay_profile job226_103 (upperHalf (lowerHalf extra103_1)) rfl (by decide +kernel) (by decide +kernel))) (join_halves _ job226_103 (upperHalf extra103_1) (pay_profile job226_103 (lowerHalf (upperHalf extra103_1)) rfl (by decide +kernel) (by decide +kernel)) (pay_profile job226_103 (upperHalf (upperHalf extra103_1)) rfl (by decide +kernel) (by decide +kernel))))
def extra105_1 := job226_105.block.steps[1]
private theorem extra105_1_paid : PrimeHeightJob Block16.row job226_105 extra105_1 :=
  (join_halves _ job226_105 extra105_1 (pay_profile job226_105 (lowerHalf extra105_1) rfl (by decide +kernel) (by decide +kernel)) (pay_profile job226_105 (upperHalf extra105_1) rfl (by decide +kernel) (by decide +kernel)))
def extra107_2 := job226_107.block.steps[2]
private theorem extra107_2_paid : PrimeHeightJob Block16.row job226_107 extra107_2 :=
  (join_halves _ job226_107 extra107_2 (pay_profile job226_107 (lowerHalf extra107_2) rfl (by decide +kernel) (by decide +kernel)) (pay_profile job226_107 (upperHalf extra107_2) rfl (by decide +kernel) (by decide +kernel)))
def extra107_3 := job226_107.block.steps[3]
private theorem extra107_3_paid : PrimeHeightJob Block16.row job226_107 extra107_3 :=
  (join_halves _ job226_107 extra107_3 (join_halves _ job226_107 (lowerHalf extra107_3) (join_halves _ job226_107 (lowerHalf (lowerHalf extra107_3)) (join_halves _ job226_107 (lowerHalf (lowerHalf (lowerHalf extra107_3))) (join_halves _ job226_107 (lowerHalf (lowerHalf (lowerHalf (lowerHalf extra107_3)))) (pay_profile job226_107 (lowerHalf (lowerHalf (lowerHalf (lowerHalf (lowerHalf extra107_3))))) rfl (by decide +kernel) (by decide +kernel)) (pay_profile job226_107 (upperHalf (lowerHalf (lowerHalf (lowerHalf (lowerHalf extra107_3))))) rfl (by decide +kernel) (by decide +kernel))) (pay_profile job226_107 (upperHalf (lowerHalf (lowerHalf (lowerHalf extra107_3)))) rfl (by decide +kernel) (by decide +kernel))) (pay_profile job226_107 (upperHalf (lowerHalf (lowerHalf extra107_3))) rfl (by decide +kernel) (by decide +kernel))) (pay_profile job226_107 (upperHalf (lowerHalf extra107_3)) rfl (by decide +kernel) (by decide +kernel))) (pay_profile job226_107 (upperHalf extra107_3) rfl (by decide +kernel) (by decide +kernel)))
def more : List (BlockJob × AbelStep) := [
  (job226_94,extra94_0),
  (job226_94,extra94_3),
  (job226_95,extra95_4),
  (job226_96,extra96_3),
  (job226_97,extra97_1),
  (job226_99,extra99_5),
  (job226_100,extra100_0),
  (job226_101,extra101_2),
  (job226_102,extra102_5),
  (job226_103,extra103_0),
  (job226_103,extra103_1),
  (job226_105,extra105_1),
  (job226_107,extra107_2),
  (job226_107,extra107_3)]
theorem more_registered (j : BlockJob) (s : AbelStep) (h : (j,s) ∈ more) : PrimeHeightJob Block16.row j s := by
  simp only [more,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact extra94_0_paid
  · exact extra94_3_paid
  · exact extra95_4_paid
  · exact extra96_3_paid
  · exact extra97_1_paid
  · exact extra99_5_paid
  · exact extra100_0_paid
  · exact extra101_2_paid
  · exact extra102_5_paid
  · exact extra103_0_paid
  · exact extra103_1_paid
  · exact extra105_1_paid
  · exact extra107_2_paid
  · exact extra107_3_paid
def priced := paid ++ more
theorem priced_count : priced.length = 47 := rfl
theorem all_registered (j : BlockJob) (s : AbelStep) (h : (j,s) ∈ priced) : PrimeHeightJob Block16.row j s := by
  rcases List.mem_append.mp h with a | b
  · exact registered j s a
  · exact more_registered j s b
#print axioms all_registered
end ClosedCusp.Height226
