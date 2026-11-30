import LegendreP2.Proofs.G25.DataDomain

/-! S9 §5. Verify the square support restrictions on the 14,506 selected
cells. The finite proof checks the recorded rational radii. DataDomain
transfers those rational inequalities to all actual primes of the cell. -/
namespace LegendreP2.Proofs.G25

set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem radius01 : rowRadiusCheck 0 = true := by decide +kernel

private theorem radius02 : rowRadiusCheck 1 = true := by decide +kernel

private theorem radius03 : rowRadiusCheck 2 = true := by decide +kernel

private theorem radius04 : rowRadiusCheck 3 = true := by decide +kernel

private theorem radius05 : rowRadiusCheck 4 = true := by decide +kernel

private theorem radius06 : rowRadiusCheck 5 = true := by decide +kernel

private theorem radius07 : rowRadiusCheck 6 = true := by decide +kernel

private theorem radius08 : rowRadiusCheck 7 = true := by decide +kernel

private theorem radius09 : rowRadiusCheck 8 = true := by decide +kernel

private theorem radius10 : rowRadiusCheck 9 = true := by decide +kernel

private theorem radius11 : rowRadiusCheck 10 = true := by decide +kernel

private theorem radius12 : rowRadiusCheck 11 = true := by decide +kernel

private theorem radius13 : rowRadiusCheck 12 = true := by decide +kernel

private theorem radius14 : rowRadiusCheck 13 = true := by decide +kernel

private theorem radius15 : rowRadiusCheck 14 = true := by decide +kernel

private theorem radius16 : rowRadiusCheck 15 = true := by decide +kernel

private theorem radius17 : rowRadiusCheck 16 = true := by decide +kernel

private theorem radius18 : rowRadiusCheck 17 = true := by decide +kernel

private theorem radius19 : rowRadiusCheck 18 = true := by decide +kernel

private theorem radius20 : rowRadiusCheck 19 = true := by decide +kernel

private theorem radius21 : rowRadiusCheck 20 = true := by decide +kernel

private theorem radius22 : rowRadiusCheck 21 = true := by decide +kernel

private theorem radius23 : rowRadiusCheck 22 = true := by decide +kernel

private theorem radius24 : rowRadiusCheck 23 = true := by decide +kernel

private theorem radius25 : rowRadiusCheck 24 = true := by decide +kernel

private theorem radius26 : rowRadiusCheck 25 = true := by decide +kernel

private theorem radius27 : rowRadiusCheck 26 = true := by decide +kernel

private theorem radius28 : rowRadiusCheck 27 = true := by decide +kernel

private theorem radius29 : rowRadiusCheck 28 = true := by decide +kernel

private theorem radius30 : rowRadiusCheck 29 = true := by decide +kernel

private theorem radius31 : rowRadiusCheck 30 = true := by decide +kernel

private theorem radius32 : rowRadiusCheck 31 = true := by decide +kernel

private theorem radius33 : rowRadiusCheck 32 = true := by decide +kernel

private theorem radius34 : rowRadiusCheck 33 = true := by decide +kernel

private theorem radius35 : rowRadiusCheck 34 = true := by decide +kernel

private theorem radius36 : rowRadiusCheck 35 = true := by decide +kernel

private theorem radius37 : rowRadiusCheck 36 = true := by decide +kernel

private theorem radius38 : rowRadiusCheck 37 = true := by decide +kernel

theorem frozen_radius_check (i : Fin 38) : rowRadiusCheck i = true := by
  fin_cases i
  · exact radius01
  · exact radius02
  · exact radius03
  · exact radius04
  · exact radius05
  · exact radius06
  · exact radius07
  · exact radius08
  · exact radius09
  · exact radius10
  · exact radius11
  · exact radius12
  · exact radius13
  · exact radius14
  · exact radius15
  · exact radius16
  · exact radius17
  · exact radius18
  · exact radius19
  · exact radius20
  · exact radius21
  · exact radius22
  · exact radius23
  · exact radius24
  · exact radius25
  · exact radius26
  · exact radius27
  · exact radius28
  · exact radius29
  · exact radius30
  · exact radius31
  · exact radius32
  · exact radius33
  · exact radius34
  · exact radius35
  · exact radius36
  · exact radius37
  · exact radius38

#print axioms frozen_radius_check

end LegendreP2.Proofs.G25
