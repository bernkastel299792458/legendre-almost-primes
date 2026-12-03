import LegendreP2.Assembly.Analytic
import LegendreP2.Proofs.H27a.Root00
import LegendreP2.Proofs.H27a.Row01
import LegendreP2.Proofs.H27a.Row02
import LegendreP2.Proofs.H27a.Row03
import LegendreP2.Proofs.H27a.Row04
import LegendreP2.Proofs.H27a.Row05
import LegendreP2.Proofs.H27a.Row06
import LegendreP2.Proofs.H27a.Row07
import LegendreP2.Proofs.H27a.Row08
import LegendreP2.Proofs.H27a.Row09
import LegendreP2.Proofs.H27a.Row10
import LegendreP2.Proofs.H27a.Row11
import LegendreP2.Proofs.H27a.Row12
import LegendreP2.Proofs.H27a.Row13
import LegendreP2.Proofs.H27a.Row14
import LegendreP2.Proofs.H27a.Row15
import LegendreP2.Proofs.H27a.Row16
import LegendreP2.Proofs.H27a.Row17
import LegendreP2.Proofs.H27a.Row18
import LegendreP2.Proofs.H27a.Row19
import LegendreP2.Proofs.H27a.Row20
import LegendreP2.Proofs.H27a.Row21
import LegendreP2.Proofs.H27a.Row22
import LegendreP2.Proofs.H27a.Row23
import LegendreP2.Proofs.H27a.Row24
import LegendreP2.Proofs.H27a.Row25
import LegendreP2.Proofs.H27a.Row26
import LegendreP2.Proofs.H27a.Row27
import LegendreP2.Proofs.H27a.Row28
import LegendreP2.Proofs.H27a.Row29
import LegendreP2.Proofs.H27a.Row30
import LegendreP2.Proofs.H27a.Row31
import LegendreP2.Proofs.H27a.Row32
import LegendreP2.Proofs.H27a.Row33
import LegendreP2.Proofs.H27a.Row34
import LegendreP2.Proofs.H27a.Row35
import LegendreP2.Proofs.H27a.Row36
import LegendreP2.Proofs.H27a.Row37
import LegendreP2.Proofs.H27a.Row38
import LegendreP2.Proofs.H27a.Row39
import LegendreP2.Proofs.H27a.Row40
import LegendreP2.Proofs.H27a.Row41
import LegendreP2.Proofs.H27a.Row42
import LegendreP2.Proofs.H27a.Row43
import LegendreP2.Proofs.H27a.Row44
import LegendreP2.Proofs.H27a.Row45
import LegendreP2.Proofs.H27a.Row46
import LegendreP2.Proofs.H27a.Row47
import LegendreP2.Proofs.H27a.Row48
import LegendreP2.Proofs.H27a.Row49
import LegendreP2.Proofs.H27a.Row50
import LegendreP2.Proofs.H27a.Row51
import LegendreP2.Proofs.H27a.Row52
import LegendreP2.Proofs.H27a.Root53
import LegendreP2.Proofs.H27a.MarkedRow00
import LegendreP2.Proofs.H27a.MarkedRow53
import LegendreP2.Proofs.H27a.BadRows
import LegendreP2.Proofs.G27.MiddleBad

/-! Q1 · Positive registrations of the 54 S8 rows `[130,339]` (H27a, S8 part only).

H27a proved the root, marked and bad-square columns of all 70 non-tight
S8/S7 rows (`H27a.middleRoots`, `middleMarks`, `middleBads`). The K1 table
replaces S7, so only the S8 part (middle indices 0–53) is used here; this file
imports the 54 S8 row modules and none of the S7 ones. Index 53 (`[325,339]`)
uses G27's `middleBadSuffix` for its bad squares, as in H27a's `Stage`. -/

namespace LegendreP2.Final

open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G27 LegendreP2.Proofs.H27a

set_option maxRecDepth 16000

theorem s8Roots : ∀ i : MiddleIndex, i.val < 54 → LegendreInputs.PrimeEstimates → RosserAPI →
    SelbergAPI → FourierAPI → MiddleRoot i := by
  rintro ⟨k,hk⟩ hlt
  change k < 54 at hlt
  match k with
  | 0 => exact root00
  | 1 => exact root01
  | 2 => exact root02
  | 3 => exact root03
  | 4 => exact root04
  | 5 => exact root05
  | 6 => exact root06
  | 7 => exact root07
  | 8 => exact root08
  | 9 => exact root09
  | 10 => exact root10
  | 11 => exact root11
  | 12 => exact root12
  | 13 => exact root13
  | 14 => exact root14
  | 15 => exact root15
  | 16 => exact root16
  | 17 => exact root17
  | 18 => exact root18
  | 19 => exact root19
  | 20 => exact root20
  | 21 => exact root21
  | 22 => exact root22
  | 23 => exact root23
  | 24 => exact root24
  | 25 => exact root25
  | 26 => exact root26
  | 27 => exact root27
  | 28 => exact root28
  | 29 => exact root29
  | 30 => exact root30
  | 31 => exact root31
  | 32 => exact root32
  | 33 => exact root33
  | 34 => exact root34
  | 35 => exact root35
  | 36 => exact root36
  | 37 => exact root37
  | 38 => exact root38
  | 39 => exact root39
  | 40 => exact root40
  | 41 => exact root41
  | 42 => exact root42
  | 43 => exact root43
  | 44 => exact root44
  | 45 => exact root45
  | 46 => exact root46
  | 47 => exact root47
  | 48 => exact root48
  | 49 => exact root49
  | 50 => exact root50
  | 51 => exact root51
  | 52 => exact root52
  | 53 => exact root53
  | k + 54 => exact absurd hlt (by omega)

theorem s8Marks : ∀ i : MiddleIndex, i.val < 54 → LegendreInputs.PrimeEstimates → RosserAPI →
    SelbergAPI → FourierAPI → MiddleMarked i := by
  rintro ⟨k,hk⟩ hlt
  change k < 54 at hlt
  match k with
  | 0 => exact mark00
  | 1 => exact mark01
  | 2 => exact mark02
  | 3 => exact mark03
  | 4 => exact mark04
  | 5 => exact mark05
  | 6 => exact mark06
  | 7 => exact mark07
  | 8 => exact mark08
  | 9 => exact mark09
  | 10 => exact mark10
  | 11 => exact mark11
  | 12 => exact mark12
  | 13 => exact mark13
  | 14 => exact mark14
  | 15 => exact mark15
  | 16 => exact mark16
  | 17 => exact mark17
  | 18 => exact mark18
  | 19 => exact mark19
  | 20 => exact mark20
  | 21 => exact mark21
  | 22 => exact mark22
  | 23 => exact mark23
  | 24 => exact mark24
  | 25 => exact mark25
  | 26 => exact mark26
  | 27 => exact mark27
  | 28 => exact mark28
  | 29 => exact mark29
  | 30 => exact mark30
  | 31 => exact mark31
  | 32 => exact mark32
  | 33 => exact mark33
  | 34 => exact mark34
  | 35 => exact mark35
  | 36 => exact mark36
  | 37 => exact mark37
  | 38 => exact mark38
  | 39 => exact mark39
  | 40 => exact mark40
  | 41 => exact mark41
  | 42 => exact mark42
  | 43 => exact mark43
  | 44 => exact mark44
  | 45 => exact mark45
  | 46 => exact mark46
  | 47 => exact mark47
  | 48 => exact mark48
  | 49 => exact mark49
  | 50 => exact mark50
  | 51 => exact mark51
  | 52 => exact mark52
  | 53 => exact mark53
  | k + 54 => exact absurd hlt (by omega)

theorem s8Bads (sq : SelbergAPI) (i : MiddleIndex) : MiddleBad i := by
  by_cases hb : i.val < 53
  · exact middleBads i hb sq
  · exact middleBadSuffix sq i (le_of_not_gt hb)

theorem s8Rows_length : s8Rows.length = 54 := by decide

/-- Every S8 row has a complete positive registration (G27's receipt). -/
theorem s8Positive (h : LegendreInputs.PrimeEstimates) :
    ∀ r ∈ s8Rows, ∃ p : PositiveReceipt, PositiveRegistration r p := by
  intro r hr
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  have hk54 : k < 54 := s8Rows_length ▸ hk
  have hkm : k < middleRows.length := by
    simp only [middleRows, List.length_append]; omega
  let i : MiddleIndex := ⟨k, hkm⟩
  have hrow : middleRow i = s8Rows[k] := by
    simp only [middleRow, List.get_eq_getElem, middleRows, i]
    exact List.getElem_append_left hk
  have reg := middleRegistration i
    (s8Roots i hk54 h Assembly.rosserAPI Assembly.selbergAPI Assembly.fourierAPI)
    (s8Marks i hk54 h Assembly.rosserAPI Assembly.selbergAPI Assembly.fourierAPI)
    (s8Bads Assembly.selbergAPI i)
  rw [hrow] at reg
  exact ⟨middleReceipt i, reg⟩

end LegendreP2.Final
