import Mertens.Range38000001Input
namespace DusartWork.Range38000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge192 : Span 6165 mask 37831429 37852981 3513668083123314 3513705184611493 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2859262325894/1000000000000) (2859294965303/1000000000000) (17449220293005/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge193 : Span 6165 mask 37852981 37874819 3513705184611493 3513741937583658 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2859294965298/1000000000000) (2859328017804/1000000000000) (17449797042907/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge194 : Span 6165 mask 37874819 37896983 3513741937583658 3513779144538511 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2859328017799/1000000000000) (2859361543120/1000000000000) (17450382062665/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge195 : Span 6165 mask 37896983 37919243 3513779144538511 3513816894322138 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2859361543115/1000000000000) (2859395192786/1000000000000) (17450969272074/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge196 : Span 6165 mask 37919243 37941593 3513816894322138 3513854770444473 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2859395192781/1000000000000) (2859428957496/1000000000000) (17451558508941/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge197 : Span 6165 mask 37941593 37963901 3513854770444473 3513892772312739 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2859428957491/1000000000000) (2859462637792/1000000000000) (17452146292498/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge198 : Span 6165 mask 37963901 37986397 3513892772312739 3513930692632795 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2859462637787/1000000000000) (2859496580744/1000000000000) (17452738679921/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge199 : Span 6165 mask 37986397 38000001 3513930692632795 3513953688771097 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2859496580739/1000000000000) (2859517096746/1000000000000) (17453096744009/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part002 : Span 6165 mask 37831429 38000001 3513668083123314 3513953688771097 :=
  (Grid.join (Grid.join (Grid.join edge192 edge193) (Grid.join edge194 edge195)) (Grid.join (Grid.join edge196 edge197) (Grid.join edge198 edge199)))
end DusartWork.Range38000001
