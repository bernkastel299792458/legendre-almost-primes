import Wheel.QuotientTable

namespace LegendreP2.Proofs.H25.WheelTables.QuotientTable

/-- Fixed-width natural numbers stored in little-endian order within each word. -/
structure Packed where
  size : ℕ
  perWord : ℕ
  bits : ℕ
  words : Array ℕ

def Packed.read (a : Packed) (j : ℕ) : ℕ :=
  if j < a.size then ((a.words[j/a.perWord]?.getD 0) >>> ((j%a.perWord)*a.bits)) % (2^a.bits) else 0

def Packed.values (a : Packed) : List ℕ := (List.range a.size).map a.read

theorem Packed.agrees (a : Packed) (j : ℕ) : a.values[j]?.getD 0 = a.read j := by
  by_cases hj : j < a.size
  · have h : j<a.values.length := by simpa [values] using hj
    rw [List.getElem?_eq_getElem h,Option.getD_some]
    simp [values]
  · have h : a.values.length≤j := by simpa [values] using (le_of_not_gt hj)
    simp [List.getElem?_eq_none h,read,hj]

def agrees (a b : Pair) : Bool := (a.hi==b.hi) && (a.lo==b.lo)

theorem agrees_iff (a b : Pair) : agrees a b = true ↔ a=b := by
  cases a; cases b; simp [agrees,Bool.and_eq_true]

#print axioms Packed.agrees
end LegendreP2.Proofs.H25.WheelTables.QuotientTable
