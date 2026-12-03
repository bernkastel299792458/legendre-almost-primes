import LastFrequencies
import AllPrices565
import AllPrices625
import AllPrices950
namespace K1Next.Wide.HardRows
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Tail LastFrequencies
noncomputable section
structure Frequencies : Prop where
  row565 : LegendreInputs.PrimeEstimates → Claim r565 plan565 16 39
  row625 : LegendreInputs.PrimeEstimates → Claim r625 plan625 11 32
  row950 : LegendreInputs.PrimeEstimates → Claim Ray.r Ray.terminalPlan 7 19

theorem good565 (pe : LegendreInputs.PrimeEstimates) (freq : Claim r565 plan565 16 39)
    (n : ℕ) (hn : 1≤n) (hc : r565.Contains (logX n)) : Good n :=
  Broad565.good pe (Prices.AllPrices565.original pe) (fun j small b idx _=>all565 pe freq j small b idx) n hn hc

theorem good625 (pe : LegendreInputs.PrimeEstimates) (freq : Claim r625 plan625 11 32)
    (n : ℕ) (hn : 1≤n) (hc : r625.Contains (logX n)) : Good n :=
  Broad625.good pe (Prices.AllPrices625.original pe) (fun j small b idx _=>all625 pe freq j small b idx) n hn hc

theorem good950 (pe : LegendreInputs.PrimeEstimates) (freq : Claim Ray.r Ray.terminalPlan 7 19)
    (n : ℕ) (hn : 1≤n) (hc : Ray.r.Contains (logX n)) : Good n :=
  Broad950.good pe (Prices.AllPrices950.original pe) (fun j small b idx _=>all950 pe freq j small b idx) n hn hc

theorem good (pe : LegendreInputs.PrimeEstimates) (freq : Frequencies)
    (n : ℕ) (hn : 1≤n) (lo : 565≤logX n) : Good n := by
  by_cases first : logX n≤625
  · apply good565 pe (freq.row565 pe) n hn
    change (565:ℝ)≤logX n ∧ ∀ h : ℚ, some (625:ℚ)=some h → logX n≤(h:ℝ)
    exact ⟨lo,by intro h eq;cases eq;exact_mod_cast first⟩
  by_cases next : logX n≤950
  · apply good625 pe (freq.row625 pe) n hn
    change (625:ℝ)≤logX n ∧ ∀ h : ℚ, some (950:ℚ)=some h → logX n≤(h:ℝ)
    exact ⟨(lt_of_not_ge first).le,by intro h eq;cases eq;exact_mod_cast next⟩
  · apply good950 pe (freq.row950 pe) n hn
    change (950:ℝ)≤logX n ∧ ∀ h : ℚ, none=some h → logX n≤(h:ℝ)
    exact ⟨(lt_of_not_ge next).le,by simp⟩
#print axioms good565
#print axioms good625
#print axioms good950
#print axioms good
end
end K1Next.Wide.HardRows

