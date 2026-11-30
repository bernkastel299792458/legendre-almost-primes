import LegendreP2.Proofs.H27b.TailChecks0
import LegendreP2.Proofs.H27b.TailChecks1
import LegendreP2.Proofs.H27b.TailChecks2
import LegendreP2.Proofs.H27b.TailChecks3
import LegendreP2.Proofs.H27b.TailChecks4
import LegendreP2.Proofs.H27b.TailChecks5

/-! S5 ASSEMBLY §4. All positive Fourier envelopes on the infinite row. -/
namespace LegendreP2.Proofs.H27b.Tail
open LegendreP2.Proofs.G27

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rootCharges (c : S5Cell) (hc : c ∈ (s5Grid 8).deduct) (L : ℝ) (hL : 950 ≤ L) : charge false c L ≤ (fee false c : ℝ) := by
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hc
  have size : j < 42 := hj
  interval_cases j
  · exact check_sound root0 L hL
  · exact check_sound root1 L hL
  · exact check_sound root2 L hL
  · exact check_sound root3 L hL
  · exact check_sound root4 L hL
  · exact check_sound root5 L hL
  · exact check_sound root6 L hL
  · exact check_sound root7 L hL
  · exact check_sound root8 L hL
  · exact check_sound root9 L hL
  · exact check_sound root10 L hL
  · exact check_sound root11 L hL
  · exact check_sound root12 L hL
  · exact check_sound root13 L hL
  · exact check_sound root14 L hL
  · exact check_sound root15 L hL
  · exact check_sound root16 L hL
  · exact check_sound root17 L hL
  · exact check_sound root18 L hL
  · exact check_sound root19 L hL
  · exact check_sound root20 L hL
  · exact check_sound root21 L hL
  · exact check_sound root22 L hL
  · exact check_sound root23 L hL
  · exact check_sound root24 L hL
  · exact check_sound root25 L hL
  · exact check_sound root26 L hL
  · exact check_sound root27 L hL
  · exact check_sound root28 L hL
  · exact check_sound root29 L hL
  · exact check_sound root30 L hL
  · exact check_sound root31 L hL
  · exact check_sound root32 L hL
  · exact check_sound root33 L hL
  · exact check_sound root34 L hL
  · exact check_sound root35 L hL
  · exact check_sound root36 L hL
  · exact check_sound root37 L hL
  · exact check_sound root38 L hL
  · exact check_sound root39 L hL
  · exact check_sound root40 L hL
  · exact check_sound root41 L hL
theorem markedCharges (c : S5Cell) (hc : c ∈ (s5Grid 8).marked) (L : ℝ) (hL : 950 ≤ L) : charge true c L ≤ (fee true c : ℝ) := by
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hc
  have size : j < 12 := hj
  interval_cases j
  · exact check_sound marked0 L hL
  · exact check_sound marked1 L hL
  · exact check_sound marked2 L hL
  · exact check_sound marked3 L hL
  · exact check_sound marked4 L hL
  · exact check_sound marked5 L hL
  · exact check_sound marked6 L hL
  · exact check_sound marked7 L hL
  · exact check_sound marked8 L hL
  · exact check_sound marked9 L hL
  · exact check_sound marked10 L hL
  · exact check_sound marked11 L hL

end LegendreP2.Proofs.H27b.Tail
