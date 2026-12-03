import AB00
import AB01
import AB02
import AB03
import AB04
import AB05
import AB06
import AB07
import AB08
import AB09
import AB10
import AB11
import AB12
import AB13
import AB14
import AB15
import AB16
import AB17
import AB18
import AB19
import AB20
import AB21
import AB22
import AB23
import AB24
namespace S9A.Row30
open LegendreP2.Skeleton LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA LegendreP2.Proofs.K4.PhaseSquareK4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
def entries : List (ℕ × ℚ) := AB00.entries ++ AB01.entries ++ AB02.entries ++ AB03.entries ++ AB04.entries ++ AB05.entries ++ AB06.entries ++ AB07.entries ++ AB08.entries ++ AB09.entries ++ AB10.entries ++ AB11.entries ++ AB12.entries ++ AB13.entries ++ AB14.entries ++ AB15.entries ++ AB16.entries ++ AB17.entries ++ AB18.entries ++ AB19.entries ++ AB20.entries ++ AB21.entries ++ AB22.entries ++ AB23.entries ++ AB24.entries
theorem paid (j : ℕ) (h : ℚ) (hm : (j,h) ∈ entries) (n : ℕ) (hn : 1 ≤ n) (hL : (frozenRow 29).band.Contains (logX n)) :
    singletonPaid (frozenRow 29).band n (ReadOnlyReview.atHeight 29 j h) := by
  simp only [entries, List.mem_append, or_assoc] at hm
  rcases hm with hsub | hsub | hsub | hsub | hsub | hsub | hsub | hsub | hsub | hsub | hsub | hsub | hsub | hsub | hsub | hsub | hsub | hsub | hsub | hsub | hsub | hsub | hsub | hsub | hsub
  exacts [AB00.paid j h hsub n hn hL, AB01.paid j h hsub n hn hL, AB02.paid j h hsub n hn hL, AB03.paid j h hsub n hn hL, AB04.paid j h hsub n hn hL, AB05.paid j h hsub n hn hL, AB06.paid j h hsub n hn hL, AB07.paid j h hsub n hn hL, AB08.paid j h hsub n hn hL, AB09.paid j h hsub n hn hL, AB10.paid j h hsub n hn hL, AB11.paid j h hsub n hn hL, AB12.paid j h hsub n hn hL, AB13.paid j h hsub n hn hL, AB14.paid j h hsub n hn hL, AB15.paid j h hsub n hn hL, AB16.paid j h hsub n hn hL, AB17.paid j h hsub n hn hL, AB18.paid j h hsub n hn hL, AB19.paid j h hsub n hn hL, AB20.paid j h hsub n hn hL, AB21.paid j h hsub n hn hL, AB22.paid j h hsub n hn hL, AB23.paid j h hsub n hn hL, AB24.paid j h hsub n hn hL]
theorem size : entries.length = 387 := by decide +kernel
#print axioms paid
end S9A.Row30
