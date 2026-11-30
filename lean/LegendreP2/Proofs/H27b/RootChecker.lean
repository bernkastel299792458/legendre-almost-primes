import LegendreP2.Proofs.H27b.RootDensity
import LegendreP2.Proofs.H27b.RootWindow
import LegendreP2.Proofs.H27b.BaseData
import LegendreP2.Proofs.H27b.MarkedChecker
import LegendreP2.Proofs.G16.F2a

/-! S5 ASSEMBLY §2. The shared root model uses checked Rosser heights
on the strict reciprocal-prime prefixes and a tag-independent Fourier
shell price for the whole block. The frequency cutoff is a free choice. -/
noncomputable section
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27 Finset

def rootStep (book : S5Cell → RootQuote) (c : S5Cell) : MarkedStep :=
  ⟨c.lo, c.hi, (book c).height⟩

def rootFrequency (n : ℕ) (c : S5Cell) : ℕ := match c.method with
  | .absolute => 2
  | .bilinear _ k => 2*(⌊Real.exp ((k:ℝ)*logX n)/2⌋₊ + 1)

theorem rootFrequency_pos (n : ℕ) (c : S5Cell) : 1 ≤ rootFrequency n c := by
  unfold rootFrequency
  split <;> omega

def rootChosenK (q : RootQuote) (n : ℕ) (c : S5Cell) : ℕ :=
  if q.halfK = 0 then rootFrequency n c else 2*q.halfK

theorem rootChosenK_pos (q : RootQuote) (n : ℕ) (c : S5Cell) : 1 ≤ rootChosenK q n c := by
  unfold rootChosenK
  split
  · exact rootFrequency_pos n c
  · omega

def rootShell (r : BandRow) (n : ℕ) (c : S5Cell) (K : ℕ) : ℝ :=
  let V := r.cut n c.hi
  let Y := Real.exp ((rootLevel r c:ℝ)*logX n)
  (r.kernel n).W * bandShellPrice (axisPrimes (r.cut n c.lo) V) (0.10331*Y) V n K

def rootModel (i : S5Index) (book : S5Cell → RootQuote) : S5Model :=
  let r := s5Row i
  ⟨fun n => r.unitMass n * (baseHeight i:ℝ),
   fun n c => r.unitMass n * markedTerm r n (rootStep book c),
   fun n c => rootShell r n c (rootChosenK (book c) n c)⟩

theorem rootCell_checked (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (f : FourierAPI) (i : S5Index) (book : S5Cell → RootQuote) (c : S5Cell)
    (ok : rootDensityCheck (s5Row i) c (book c) = true) :
    S5RootCell i (rootModel i book) c := by
  classical
  intro n hn hc
  let r := s5Row i
  let z := r.cut n c.lo
  let V := r.cut n c.hi
  let P := axisPrimes z V
  let Y := Real.exp ((rootLevel r c:ℝ)*logX n)
  let w := (r.kernel n).W
  let h := ((book c).height:ℝ)
  let M := r.unitMass n
  obtain ⟨hz,hzv,hw,t,cap,den⟩ := rootDensity_sound pe rs i c (book c) ok n hc
  let err (p : ℕ) := treeLatticeError .upper n 0 p z t Y
  have hδ : (r.delta:ℝ) = 0 := by rw [(s5Frozen i).hard]; norm_num
  have main p (hp : p ∈ P) : w * quotientSift n 0 p p ≤ (M*h)*(p:ℝ)⁻¹ + w*err p := by
    obtain ⟨hpr,hlo,_⟩ := axis_mem.mp hp
    have ht := (hardQuotient_mono n p hlo).trans (quotientTree_bounds rs n 0 p z t Y hz).2
    rw [quotientTree_expansion LegendreP2.Proofs.G16.residue_mass _ _ _ _ _ _ _ hn hpr.pos (by norm_num)] at ht
    have fac : (1-(0:ℝ))*(2*n)/(2*(p:ℝ)) = (n:ℝ)*(p:ℝ)⁻¹ := by
      rw [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [fac] at ht
    have he := mul_le_mul_of_nonneg_left ht hw
    have hd := mul_le_mul_of_nonneg_right den (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) p))
    change (w*n*densityMain .upper (oddPrimes z) t Y)*(p:ℝ)⁻¹ ≤ (M*h)*(p:ℝ)⁻¹ at hd
    change w * quotientSift n 0 p p ≤ w * (((n:ℝ)*(p:ℝ)⁻¹)*
      densityMain .upper (oddPrimes z) t Y + err p) at he
    ring_nf at hd he ⊢
    linarith only [hd,he]
  have cost := bandShell_sound f .upper z t Y (0.10331*Y) V P n (rootChosenK (book c) n c) hn
    (rootChosenK_pos (book c) n c) (fun p hp => ⟨(axis_mem.mp hp).1,
      by exact_mod_cast hz.trans_le (axis_mem.mp hp).2.1, (axis_mem.mp hp).2.2.le⟩) cap
  have hsum := sum_le_sum main
  rw [sum_add_distrib, ← mul_sum P _ (M*h), ← mul_sum P err w] at hsum
  have mass := axis_mass hzv
  change (∑ p ∈ P, (p:ℝ)⁻¹) = _ at mass
  rw [mass] at hsum
  rw [root_prefix_sub r n _ _ hzv]
  change (∑ p ∈ P, w*quotientSift n r.delta p p) ≤
    M * (h * (LegendreInputs.Hleft V - LegendreInputs.Hleft z)) +
    w*bandShellPrice P (0.10331*Y) V n (rootChosenK (book c) n c)
  rw [hδ, ← mul_assoc]
  exact hsum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left cost hw))

def rootAbelCheck (i : S5Index) (book : S5Cell → RootQuote) : Bool :=
  let r := s5Row i
  let ss := (s5Grid i).deduct.map (rootStep book)
  markedFit (r.lo*r.tau) (s5Grid i).cut r.b ss &&
    decide (markedCap (r.lo*r.tau) 0 r.b ss ≤ baseHeight i - (s5Caps i).rootMain)

theorem rootMain_checked (pe : LegendreInputs.PrimeEstimates) (i : S5Index)
    (book : S5Cell → RootQuote) (ok : rootAbelCheck i book = true) :
    S5RootMain i (rootModel i book) := by
  intro n _ hc
  let r := s5Row i
  let bs := (s5Grid i).deduct
  obtain ⟨fit,paid⟩ := Bool.and_eq_true_iff.mp ok
  have bound := s5AbelUpper pe i n hc (s5Grid i).cut r.b _ _ fit (of_decide_eq_true paid)
  have sum (cs : List S5Cell) :
      (cs.map ((rootModel i book).main n)).sum =
        r.unitMass n * ((cs.map (rootStep book)).map (markedTerm r n)).sum := by
    induction cs with
    | nil => simp
    | cons c cs ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]; rfl
  rw [sum]
  change _ ≤ r.unitMass n * (baseHeight i:ℝ) - _
  rw [le_sub_iff_add_le', ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (s5Mass_nonneg i n hc)
  rw [Rat.cast_sub] at bound
  linarith

end LegendreP2.Proofs.H27b
