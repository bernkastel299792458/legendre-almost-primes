import LegendreP2.Statement
import LegendreP2.Assembly.Main
import WindowUnion
import OriginalScheme
import S8Through161
import SmoothPrices.S8Mid184B33
import SmoothPrices.S8Mid187RapidB35
import SmoothPrices.MiddleShort.R198.B004
import SmoothPrices.MiddleAux.R199Light.Complete
import S8.Medium293.R230Final00
import S8.RealRows.Bank293Row254Closed
import S8.RealRows.Bank293Row265Closed
import S8.RealRows.Bank293Row268Closed
import S8.RealRows.Linked272Closed
import SmoothPrices.S8Unconditional279
import SmoothPrices.S8Unconditional290
import SmoothPrices.S8Unconditional306
import SmoothPrices.S8Done325
import PrimeAlternative.SmoothSquares.UniformRows.TailBundle

/-!
# Merged assembly (Plan A)

Every window proved in the `Work/` tree is a theorem about an arbitrary
`LegendreInputs.PrimeEstimates`; here they are instantiated with the estimates derived
from the single external input `Dusart56` (Dusart 2018, Thm 5.6).

What remains open are the five S8 windows listed as hypotheses of `main`.
-/

namespace LegendreP2.Merged
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
open ConsecutiveSquares ConsecutiveSquares.WindowUnion
set_option maxRecDepth 400000
set_option maxHeartbeats 0

/-- `Paid a b`: every `n ≥ 1` with `a ≤ log(n²) ≤ b` has an almost prime in `(n², (n+1)²)`. -/
abbrev Paid (a b : ℚ) : Prop := ConsecutiveSquares.WindowUnion.Paid a b

private theorem band (lo hi : ℚ) {n : ℕ} (l : (lo:ℝ) ≤ logX n) (h : logX n ≤ (hi:ℝ)) :
    (lo:ℝ) ≤ logX n ∧ ∀ x : ℚ, some hi = some x → logX n ≤ (x:ℝ) :=
  ⟨l, by intro x eq; cases eq; exact h⟩

section
variable (pe : LegendreInputs.PrimeEstimates)
include pe

theorem low161 (n : ℕ) (hn : 1 ≤ n) (h : logX n ≤ ((161:ℚ):ℝ)) : Good n :=
  OriginalScheme.lowerBand pe S8Through161.rows 161 (by decide +kernel) S8Through161.certified n hn h

theorem p184 : Paid 184 187 := fun n hn l h => Mid184Complete.good pe n hn (band 184 187 l h)
theorem p187 : Paid 187 190 := fun n hn l h => Mid187Complete.good pe n hn (band 187 190 l h)
theorem p198 : Paid 198 199 := fun n hn l h => Mid198ShortLocalRow20Complete.good pe n hn (band 198 199 l h)
theorem p199 : Paid 199 200 := fun n hn l h => Aux199LightFunding.good pe n hn (band 199 200 l h)
theorem p230 : Paid 230 232 :=
  ofBand rfl rfl (GrantRows.good pe _ (S8RowBasis.mem 36) (Medium293Row230.Closed.filled pe))
theorem p254 : Paid 254 258 :=
  ofBand rfl rfl (GrantRows.good pe _ (S8RowBasis.mem 45) (Bank293Row254.Collected.registered pe))
theorem p265 : Paid 265 268 :=
  ofBand rfl rfl (GrantRows.good pe _ (S8RowBasis.mem 47) (Bank293Row265.Collected.registered pe))
theorem p268 : Paid 268 272 :=
  ofBand rfl rfl (GrantRows.good pe _ (S8RowBasis.mem 48) (Bank293Row268.Collected.registered pe))
theorem p272 : Paid 272 279 :=
  ofBand rfl rfl (GrantRows.good pe _ (S8RowBasis.mem 49) (Common272.Collected.registered pe))
theorem p279 : Paid 279 290 := fun n hn l h =>
  GrantRows.good pe Funded279.r (S8RowBasis.mem 50) (K1Next.SmoothPrices.S8Row279.paid pe) n hn (band 279 290 l h)
theorem p290 : Paid 290 306 := fun n hn l h =>
  GrantRows.good pe Funded290.r (S8RowBasis.mem 51) (Sparse290.Condensed.registered pe) n hn (band 290 306 l h)
theorem p306 : Paid 306 325 := fun n hn l h =>
  GrantRows.good pe Funded306.r (S8RowBasis.mem 52) (K1Next.SmoothPrices.S8Row306.paid pe) n hn (band 306 325 l h)
theorem p325 : Paid 325 339 := fun n hn l h =>
  K1Next.SmoothPrices.S8Row325.good pe n hn (by exact_mod_cast l) (by exact_mod_cast h)
theorem above339 (n : ℕ) (hn : 1 ≤ n) (h : ((339:ℚ):ℝ) ≤ logX n) : Good n :=
  PrimeAlternative.SmoothSquares.PackedRows.good pe n hn (by exact_mod_cast h)
end

/-- The theorem from any explicit prime estimates, with the five open S8 windows as hypotheses. -/
theorem fromEstimates (pe : LegendreInputs.PrimeEstimates)
    (gap161to184 : Paid 161 184) (gap190to198 : Paid 190 198) (gap200to230 : Paid 200 230)
    (gap232to254 : Paid 232 254) (gap258to265 : Paid 258 265) : LegendreAlmostPrime := by
  apply ConsecutiveSquares.WindowUnion.finish (a := (161:ℚ)) (b := (339:ℚ)) (low161 pe) _ (above339 pe)
  exact join (b:=325) (c:=325) (by decide +kernel) (join (b:=306) (c:=306) (by decide +kernel)
    (join (b:=290) (c:=290) (by decide +kernel) (join (b:=279) (c:=279) (by decide +kernel)
    (join (b:=272) (c:=272) (by decide +kernel) (join (b:=268) (c:=268) (by decide +kernel)
    (join (b:=265) (c:=265) (by decide +kernel) (join (b:=258) (c:=258) (by decide +kernel)
    (join (b:=254) (c:=254) (by decide +kernel) (join (b:=232) (c:=232) (by decide +kernel)
    (join (b:=230) (c:=230) (by decide +kernel) (join (b:=200) (c:=200) (by decide +kernel)
    (join (b:=199) (c:=199) (by decide +kernel) (join (b:=198) (c:=198) (by decide +kernel)
    (join (b:=190) (c:=190) (by decide +kernel) (join (b:=187) (c:=187) (by decide +kernel)
    (join (b:=184) (c:=184) (by decide +kernel) gap161to184 (p184 pe)) (p187 pe)) gap190to198)
    (p198 pe)) (p199 pe)) gap200to230) (p230 pe)) gap232to254) (p254 pe)) gap258to265) (p265 pe))
    (p268 pe)) (p272 pe)) (p279 pe)) (p290 pe)) (p306 pe)) (p325 pe)

/-- **Main theorem (Plan A).** The only external input is Dusart (2018), Theorem 5.6, as an explicit
hypothesis; the five hypotheses `gap…` are the S8 windows not yet proved. -/
theorem main (h : LegendreInputs.Dusart56)
    (gap161to184 : Paid 161 184) (gap190to198 : Paid 190 198) (gap200to230 : Paid 200 230)
    (gap232to254 : Paid 232 254) (gap258to265 : Paid 258 265) : LegendreAlmostPrime :=
  fromEstimates (Assembly.derive h) gap161to184 gap190to198 gap200to230 gap232to254 gap258to265

end LegendreP2.Merged
