import SmoothPrices.S8SparseWheel

namespace ClosedCusp.PyramidCaps
open LegendreP2.Skeleton LegendreP2.Proofs H25 H25.WheelTables
open H25.FutureWheel37Sieve QuotientTable K1Next.SmoothPrices.SparseWheel

private theorem count_le (W s n : ℕ) : wheelCount W s n ≤ n := by
  simpa [wheelCount] using
    (Finset.card_le_card (Finset.filter_subset (fun i : ℕ => (s+i).Coprime W) (Finset.range n)))

/-- Changing the width of a translated interval by d changes its count by at most d. -/
theorem moveBound (W s n k : ℕ) : wheelCount W s n ≤ wheelCount W s k + (n-k) := by
  by_cases h : n≤k
  · exact (wc_mono W s h).trans (Nat.le_add_right _ _)
  · have eq : k+(n-k)=n := by omega
    have split := wc_add W s k (n-k)
    rw [eq] at split
    have tail := count_le W (s+k) (n-k)
    omega

/-- All entries may use distinct integer widths. The out-of-range table value is trivial. -/
structure Grid where
  count : ℕ
  width : ℕ → ℕ
  top : ℕ → ℕ
  bottom : ℕ → ℕ
  upperIndex : ℕ → ℕ
  lowerIndex : ℕ → ℕ

/-- Consecutive widths up to twice the resolution, then the same number of subdivisions
of each subsequent dyadic band. The proof checker also permits other grids. -/
def widthAt (resolution i : ℕ) : ℕ :=
  if i<resolution then i else 2^(i/resolution-1)*(resolution+i%resolution)

def before (resolution n : ℕ) : ℕ :=
  if n<resolution then n else
    let shift:=n.log2-resolution.log2
    shift*resolution+n/2^shift

def dyadic (resolution size : ℕ) (top bottom : Packed) : Grid where
  count:=size
  width:=widthAt resolution
  top:=top.read
  bottom:=bottom.read
  lowerIndex:=before resolution
  upperIndex:=fun n=>
    let i:=before resolution n
    if widthAt resolution i=n then i else i+1

def Grid.atWidth (g : Grid) (W : ℕ) : Stage :=
  ⟨W,fun n =>
    let i:=g.upperIndex n
    if i<g.count then g.top i + (n-g.width i) else n,
   fun n =>
    let i:=g.lowerIndex n
    if i<g.count then g.bottom i - (g.width i-n) else 0⟩

def Grid.Sound (g : Grid) (W : ℕ) : Prop :=
  ∀ i, i<g.count → ∀ s, wheelCount W s (g.width i) ≤ g.top i ∧ g.bottom i ≤ wheelCount W s (g.width i)

theorem Grid.valid {g : Grid} {W : ℕ} (v : g.Sound W) : Valid (g.atWidth W) := by
  intro n s
  change wheelCount W s n ≤ (if g.upperIndex n<g.count then _ else n) ∧
    (if g.lowerIndex n<g.count then _ else 0) ≤ wheelCount W s n
  constructor
  · split
    · rename_i h
      exact (moveBound W s n _).trans (Nat.add_le_add_right ((v _ h s).1) _)
    · exact count_le _ _ _
  · split
    · rename_i h
      have a:=(v _ h s).2
      have b:=moveBound W s (g.width (g.lowerIndex n)) n
      omega
    · exact Nat.zero_le _

/-- Each width may take its best upper and lower from different source widths. -/
def cellCheck (previous : Stage) (g : Grid) (topSource bottomSource : ℕ → ℕ) (i : ℕ) : Bool :=
  decide (previous.upper (topSource i) + (g.width i-topSource i) ≤ g.top i ∧
    g.bottom i ≤ previous.lower (bottomSource i) - (bottomSource i-g.width i))

theorem certify {previous : Stage} (source : Valid previous) (g : Grid)
    (topSource bottomSource : ℕ → ℕ)
    (checks : Between (cellCheck previous g topSource bottomSource) 0 g.count) :
    g.Sound previous.modulus := by
  intro i hi s
  have tested := of_decide_eq_true (checks i (Nat.zero_le _) hi)
  have top := (source (topSource i) s).1
  have bottom := (source (bottomSource i) s).2
  have h := moveBound previous.modulus s (g.width i) (topSource i)
  have l := moveBound previous.modulus s (bottomSource i) (g.width i)
  change previous.upper (topSource i) + (g.width i-topSource i) ≤ g.top i ∧
    g.bottom i ≤ previous.lower (bottomSource i) - (bottomSource i-g.width i) at tested
  omega

theorem pushGrid {a : Grid} {W p : ℕ} (ok : a.Sound W) (prime : p.Prime) (cop : p.Coprime W)
    (b : Grid) (upperAt lowerAt : ℕ → ℕ)
    (checks : Between (cellCheck (push (a.atWidth W) p) b upperAt lowerAt) 0 b.count) :
    b.Sound (p*W) :=
  certify (push_valid (Grid.valid ok) prime cop) b upperAt lowerAt checks

theorem capTable {g : Grid} {P : PrimeTail} (grid : g.Sound P.wheel.period)
    (qs : List (ℕ×ℕ)) (checks : qs.all (fun q=>decide ((g.atWidth P.wheel.period).upper q.1≤q.2))=true) :
    P.wheel.CapTable qs := by
  intro q member s
  exact ((Grid.valid grid q.1 s).1).trans (of_decide_eq_true (List.all_eq_true.mp checks q member))

#print axioms Grid.valid
#print axioms pushGrid
#print axioms capTable
end ClosedCusp.PyramidCaps
