import S9High.S8Full130Part0
import S9High.S8Full130Part96
import S9High.S8Full130Part192
import S9High.S8Full130Part288
import S9High.S8Full130Part384
import S9High.S8Full130Part480
import S9High.S8Full130Part576
import S9High.S8Full130Part672
import S9High.S8Full130Part768
import S9High.S8Full130Part864
import S9High.S8Full130Part960
import S9High.S8Full130Part1056
import S9High.S8Full130Part1152
import S9High.S8Full130Part1248
import S9High.S8Full130Part1344
import S9High.S8Full130Part1440
import S9High.S8Full130Part1536
import S9High.S8Full130Part1632
import S9High.S8Full130Part1728
import Wheel.S8Grid130Registration
import GrantRows
namespace ClosedCusp.S8Full130
open LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
theorem paid (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front) : PrimeHeightJob row job s := by
  obtain ⟨p,hp,hs⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · exact paidfront0 pe s hs
  rcases hp with rfl | hp
  · exact paidfront96 pe s hs
  rcases hp with rfl | hp
  · exact paidfront192 pe s hs
  rcases hp with rfl | hp
  · exact paidfront288 pe s hs
  rcases hp with rfl | hp
  · exact paidfront384 pe s hs
  rcases hp with rfl | hp
  · exact paidfront480 pe s hs
  rcases hp with rfl | hp
  · exact paidfront576 pe s hs
  rcases hp with rfl | hp
  · exact paidfront672 pe s hs
  rcases hp with rfl | hp
  · exact paidfront768 pe s hs
  rcases hp with rfl | hp
  · exact paidfront864 pe s hs
  rcases hp with rfl | hp
  · exact paidfront960 pe s hs
  rcases hp with rfl | hp
  · exact paidfront1056 pe s hs
  rcases hp with rfl | hp
  · exact paidfront1152 pe s hs
  rcases hp with rfl | hp
  · exact paidfront1248 pe s hs
  rcases hp with rfl | hp
  · exact paidfront1344 pe s hs
  rcases hp with rfl | hp
  · exact paidfront1440 pe s hs
  rcases hp with rfl | hp
  · exact paidfront1536 pe s hs
  rcases hp with rfl | hp
  · exact paidfront1632 pe s hs
  subst p
  exact paidfront1728 pe s hs
theorem registered (pe : LegendreInputs.PrimeEstimates) : NegativeRegistration {row with cost:=tariff} plan := by
  refine ⟨budget,?_,?_⟩
  · intro j hj s hs
    change j∈[job] at hj
    obtain rfl := List.mem_singleton.mp hj
    rcases List.mem_append.mp hs with hf|hb
    · exact paid pe s hf
    · exact S8Grid130.paid s hb
  · intro j hj ne
    change j∈[job] at hj
    obtain rfl := List.mem_singleton.mp hj
    exact False.elim (ne rfl)
theorem goal (pe : LegendreInputs.PrimeEstimates) : GrantRows.RowGoal row := ⟨tariff,affordable,plan,registered pe⟩
#print axioms goal
end ClosedCusp.S8Full130
