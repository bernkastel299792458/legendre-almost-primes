import LegendreP2.Proofs.H27a.BadFrom00
import LegendreP2.Proofs.H27a.BadFrom08
import LegendreP2.Proofs.H27a.BadFrom16
import LegendreP2.Proofs.H27a.BadFrom24
import LegendreP2.Proofs.H27a.BadFrom32
import LegendreP2.Proofs.H27a.BadFrom40
import LegendreP2.Proofs.H27a.BadFrom48

/-! S8 §3. Discharge the entire bads argument of G27.middlePositiveTable. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton LegendreP2.Proofs.G27

theorem middleBads : ∀ i : MiddleIndex, i.val < 53 → SelbergAPI → MiddleBad i := by
  rintro ⟨k,hk⟩ h _
  change k < 53 at h
  match k with
    | 0 => exact bad00
    | 1 => exact bad01
    | 2 => exact bad02
    | 3 => exact bad03
    | 4 => exact bad04
    | 5 => exact bad05
    | 6 => exact bad06
    | 7 => exact bad07
    | 8 => exact bad08
    | 9 => exact bad09
    | 10 => exact bad10
    | 11 => exact bad11
    | 12 => exact bad12
    | 13 => exact bad13
    | 14 => exact bad14
    | 15 => exact bad15
    | 16 => exact bad16
    | 17 => exact bad17
    | 18 => exact bad18
    | 19 => exact bad19
    | 20 => exact bad20
    | 21 => exact bad21
    | 22 => exact bad22
    | 23 => exact bad23
    | 24 => exact bad24
    | 25 => exact bad25
    | 26 => exact bad26
    | 27 => exact bad27
    | 28 => exact bad28
    | 29 => exact bad29
    | 30 => exact bad30
    | 31 => exact bad31
    | 32 => exact bad32
    | 33 => exact bad33
    | 34 => exact bad34
    | 35 => exact bad35
    | 36 => exact bad36
    | 37 => exact bad37
    | 38 => exact bad38
    | 39 => exact bad39
    | 40 => exact bad40
    | 41 => exact bad41
    | 42 => exact bad42
    | 43 => exact bad43
    | 44 => exact bad44
    | 45 => exact bad45
    | 46 => exact bad46
    | 47 => exact bad47
    | 48 => exact bad48
    | 49 => exact bad49
    | 50 => exact bad50
    | 51 => exact bad51
    | 52 => exact bad52
    | k+53 => omega

#print axioms middleBads
end LegendreP2.Proofs.H27a
