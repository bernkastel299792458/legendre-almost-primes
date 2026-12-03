import S8.MiddleWheel.Short97
import Wheel.Shared.P73U2
import Wheel.Shared.P109U2
import Wheel.Shared.P97U2
import Wheel.Shared.P67U2
import CutRow29At1Over20Curve13Over10Window217To218Span6Stop780
import RowWheel
import Wheel.DirectGrid
namespace ClosedCusp.SmallWheel217
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
open CutRow29At1Over20Curve13Over10Window217To218Span6Stop780
theorem admiss : row.Admissible := by decide +kernel
theorem degree : row.DegreeOK := CutRow29At1Over20Curve13Over10Window217To218Span6Stop780.degree
def p281 : PrimeTail where
  cutoff := 281
  primes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281]
  prime := by decide +kernel
  coprime := by decide +kernel
  positive := by decide +kernel
  factors := by
    have e : FutureWheel37Sieve.modulus (FutureWheel37Sieve.modulus 2310 [13,17,19]) [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281] = ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281] : List ℕ).prod := by decide +kernel
    rw [e]; exact factors_of_prime_list _ 281 (by decide +kernel) (by decide +kernel)

open FutureWheel37Sieve QuotientTable
open K1Next.SmoothPrices.SparseWheel
abbrev shortCap := Base.value Base.top2310
def removed : List ℕ := [283, 293]
private theorem removedPrime (p : ℕ) (h : p∈removed) : p.Prime := by
  simp only [removed,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> norm_num
theorem recover (es smaller refs : List (ℕ×ℕ))
    (eq : es=smaller.map (fun x=>(x.1,x.2+UndoWheelList.cost shortCap removed x.1)))
    (check : SumWheelBounds.check 624 WheelBank293D64.widths.read WheelBank293D64.counts.read smaller refs=true) :
    p281.wheel.CapTable es :=
  UndoWheelList.cap (A:=2310) shortCap (fun s n=>(Base.bound s n).1) removed p281.wheel
    (by decide +kernel) removedPrime (by decide +kernel) (by decide +kernel) es smaller refs eq check
#print axioms recover
theorem recover97 (es smaller refs : List (ℕ×ℕ))
    (eq : es=smaller.map (fun x=>(x.1,x.2+UndoWheelList.cost SmallWheel97.value removed x.1)))
    (check : SumWheelBounds.check 624 WheelBank293D64.widths.read WheelBank293D64.counts.read smaller refs=true) :
    p281.wheel.CapTable es :=
  UndoWheelList.cap (A:=p97.wheel.period) SmallWheel97.value SmallWheel97.sound removed p281.wheel
    (by decide +kernel) removedPrime (by decide +kernel) (by decide +kernel) es smaller refs eq check
#print axioms recover97
end ClosedCusp.SmallWheel217
