import LegendreP2.Proofs.H25.LPWidths
import LegendreP2.Proofs.H25.Payment
import LegendreP2.Proofs.H25.FutureWheel37Sieve

/-! S9 §5, L9 (row 37, wheel cells). A cell is paid from a table of all-translate
caps for the wheel of all primes up to 113. Closed sub-windows of `L` and
half-open sub-cells of the outer prime keep the frozen height. Each leaf walks
the integer block widths between its two rational width bounds. -/
namespace LegendreP2.Proofs.H25.FutureWheel37Cap
open LegendreP2.Skeleton LegendreP2.Proofs.G25 LegendreP2.Proofs.H25 LegendreP2.Interval
open LegendreP2.Proofs.H25.FutureWheel37Sieve

def allPrimes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]

def capPeriod : ℕ := allPrimes.prod

theorem allPrimes_prime : ∀ p ∈ allPrimes, p.Prime := by decide +kernel

theorem capPeriod_pos : 0 < capPeriod := List.prod_pos (fun p h => (allPrimes_prime p h).pos)

theorem capPeriod_factors : ∀ t ∈ capPeriod.primeFactors, t ≤ 113 := by
  intro t ht
  obtain ⟨tp, td, _⟩ := Nat.mem_primeFactors.mp ht
  obtain ⟨a, ha, hda⟩ := (Prime.dvd_prod_iff tp.prime).mp td
  have e : t = a := (Nat.prime_dvd_prime_iff_eq tp (allPrimes_prime a ha)).mp hda
  have all : ∀ a ∈ allPrimes, a ≤ 113 := by decide
  exact e ▸ all a ha

def CapTable (t : List (ℕ × ℕ)) : Prop := ∀ c ∈ t, ∀ s, wheelCount capPeriod s c.1 ≤ c.2

def skipBelow (n : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | c :: cs => if c.1 < n then skipBelow n cs else c :: cs

theorem skipBelow_mem (n : ℕ) : ∀ (l : List (ℕ × ℕ)), ∀ c ∈ skipBelow n l, c ∈ l
  | [], _, h => h
  | d :: ds, c, h => by
    simp only [skipBelow] at h
    split at h
    · exact List.mem_cons_of_mem _ (skipBelow_mem n ds c h)
    · exact h

private theorem chain_sound {price fee high : ℚ} (hf : 0 ≤ fee) (x : ℝ) (hx : x ≤ high)
    (cs : List (ℕ × ℕ)) (low : ℚ) (hl : (low:ℝ) ≤ x)
    (ok : lpChain price fee high low cs = true) :
    ∃ c ∈ cs, x ≤ c.1 ∧ (price:ℝ)*c.2 ≤ (fee:ℝ)*x := by
  induction cs generalizing low with
  | nil => simp [lpChain] at ok
  | cons c cs ih =>
    simp only [lpChain, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
    by_cases fits : x ≤ c.1
    · refine ⟨c, List.mem_cons_self, fits, ?_⟩
      have h := (Rat.cast_le (K := ℝ)).mpr ok.1
      push_cast at h
      exact h.trans (mul_le_mul_of_nonneg_left hl (Rat.cast_nonneg.mpr hf))
    · have next : lpChain price fee high c.1 cs = true := ok.2.resolve_left
        (fun bound => fits (hx.trans (by exact_mod_cast bound)))
      obtain ⟨p, hp, hp₁, hp₂⟩ := ih (c.1:ℚ) (by exact_mod_cast (le_of_not_ge fits)) next
      exact ⟨p,List.mem_cons_of_mem _ hp,hp₁,hp₂⟩

def leafCheck (blocks : List (ℕ × ℕ)) (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  decide (0 < r.lo ∧ 0 < r.tau ∧ 0 < r.delta ∧ r.delta < 1 ∧
    0 ≤ r.a ∧ 0 ≤ e.lo ∧ e.lo ≤ e.hi ∧ 0 ≤ 1/2-r.tau*e.hi ∧
    0 ≤ r.curve*9*(r.U-1/3) ∧ 0 ≤ e.height ∧
    113 < (expPoint 16 (r.tau*r.a*r.lo)).lo) &&
    lpChain (lpAmp r e*r.tau*hi) e.height (profileWidths r hi e).hi (profileWidths r hi e).lo
      (skipBelow ⌈(profileWidths r hi e).lo⌉₊ blocks)

theorem leaf_job {blocks : List (ℕ × ℕ)} (caps : CapTable blocks)
    {r : BandRow} {hi : ℚ} {e : AbelStep} (hh : r.hi = some hi)
    (ok : leafCheck blocks r hi e = true) : WheelCountJob r e := by
  simp only [leafCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hl,ht,hd,hd1,ha,he0,he,hx,hm,hfee,hcut⟩,hchain⟩ := ok
  intro n hn hc q mem
  let ell := (r.tau:ℝ)*logX n
  let x := (1-(r.delta:ℝ))*(2*n)/q
  have pos := Rat.cast_pos (K := ℝ) |>.mpr ht
  have hell : 0 < ell := mul_pos pos ((Rat.cast_pos.mpr hl).trans_le hc.1)
  have hEll : ell ≤ (r.tau:ℝ)*hi := mul_le_mul_of_nonneg_left
    (hc.2 hi (by simp [hh])) pos.le
  have hq := (Nat.prime_of_mem_primesBelow (show q ∈ Nat.primesBelow _ from mem.1)).pos
  have hg := profileWidth_bounds r hi e n q hn hc hh ht hd1 he hx mem
  obtain ⟨p,hp,hlen,hpr⟩ := chain_sound hfee x hg.2 _ (profileWidths r hi e).lo hg.1 hchain
  have hp' : p ∈ blocks := skipBelow_mem _ _ p hp
  have hz : (113:ℝ) < (r.kernel n).z := by
    have h' := ((Rat.cast_lt (K := ℝ)).mpr hcut).trans_le (expPoint_sound 16 _).1
    push_cast at h'
    change _ < r.cut n r.a
    rw [cut_exponential,mul_right_comm]
    exact h'.trans_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc.1
      (mul_nonneg pos.le (Rat.cast_nonneg.mpr ha))))
  have mass := quotientMass_le_shifted_wheel r n q capPeriod p.1 p.2 (r.kernel n).z
    hn hq capPeriod_pos (Rat.cast_pos.mpr hd) ((div_le_iff₀ (Nat.cast_pos.mpr hq)).mp hlen)
    (fun t ht => (show (t:ℝ) ≤ 113 by exact_mod_cast capPeriod_factors t ht).trans_lt hz)
    (caps p hp')
  have heq := mem.2
  rw [cut_exponential] at heq
  have tlo : (e.lo:ℝ) ≤ Real.log q / Real.log (r.kernel n).D := by
    change (e.lo:ℝ) ≤ Real.log q / Real.log (Real.exp ell)
    rw [Real.log_exp,le_div_iff₀ hell,mul_comm]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) heq
  have hcoef := (Rat.cast_nonneg (K := ℝ)).mpr hm
  push_cast at hcoef
  have hA : (r.kernel n).W - (r.kernel n).w q ≤ (lpAmp r e:ℝ) := by
    dsimp only [lpAmp]
    push_cast
    apply sub_le_sub_left
    apply min_le_min le_rfl (min_le_min (sub_le_sub_right tlo _) _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Rat.cast_nonneg.mpr he0) tlo 2) hcoef
  have hA0 := sub_nonneg.mpr (min_le_left _ _ : (r.kernel n).w q ≤ (r.kernel n).W)
  have normpay : (lpAmp r e:ℝ)*p.2 ≤ x*e.height/ell := by
    apply (le_div_iff₀ hell).mpr
    push_cast at hpr
    calc
      _ ≤ (lpAmp r e:ℝ)*p.2*((r.tau:ℝ)*hi) :=
        mul_le_mul_of_nonneg_left hEll (mul_nonneg (hA0.trans hA) (Nat.cast_nonneg _))
      _ = ((lpAmp r e:ℝ)*r.tau*hi)*p.2 := by ring
      _ ≤ _ := hpr.trans_eq (mul_comm ..)
  exact (mul_le_mul_of_nonneg_left mass hA0).trans
    ((mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)).trans
      (normpay.trans_eq (by dsimp [BandRow.unitMass,x,ell]; ring)))

inductive CapTree
  | leaf
  | slab (left right : CapTree)
  | cut (left right : CapTree)

def CapTree.check (blocks : List (ℕ × ℕ)) : CapTree → BandRow → ℚ → AbelStep → Bool
  | .leaf, r, b, e => leafCheck blocks r b e
  | .slab l h, r, b, e =>
    let m := (r.lo+b)/2
    l.check blocks (restrictWindow r r.lo m) m e && h.check blocks (restrictWindow r m b) b e
  | .cut l h, r, b, e =>
    let m := (e.lo+e.hi)/2
    l.check blocks r b { e with hi := m } && h.check blocks r b { e with lo := m }

theorem CapTree.job {blocks : List (ℕ × ℕ)} (caps : CapTable blocks) (t : CapTree)
    {r : BandRow} {b : ℚ} {e : AbelStep} (hb : r.hi = some b)
    (ok : t.check blocks r b e = true) : WheelCountJob r e := by
  induction t generalizing r b e with
  | leaf => exact leaf_job caps hb ok
  | slab l h ihl ihr =>
    simp only [check,Bool.and_eq_true] at ok
    intro n hn hc q mem
    by_cases hm : logX n ≤ (((r.lo+b)/2 : ℚ) : ℝ)
    · exact ihl (r := restrictWindow r r.lo ((r.lo+b)/2)) rfl ok.1 n hn
        ⟨hc.1,by simpa [restrictWindow] using hm⟩ q mem
    · exact ihr (r := restrictWindow r ((r.lo+b)/2) b) rfl ok.2 n hn
        ⟨le_of_not_ge hm,by simpa [restrictWindow] using hc.2 b (by simp [hb])⟩ q mem
  | cut l h ihl ihr =>
    simp only [check,Bool.and_eq_true] at ok
    intro n hn hc q mem
    by_cases hm : (q:ℝ) < r.cut n ((e.lo+e.hi)/2)
    · exact ihl (e := {e with hi := (e.lo+e.hi)/2}) hb ok.1 n hn hc q
        ⟨G22.mem_primesLT_iff.mpr ⟨(G22.mem_primesLT_iff.mp mem.1).1,hm⟩, mem.2⟩
    · exact ihr (e := {e with lo := (e.lo+e.hi)/2}) hb ok.2 n hn hc q
        ⟨mem.1, le_of_not_gt hm⟩

def CapTree.atIndex (t : CapTree) (blocks : List (ℕ × ℕ)) (i : Fin 38) (j : ℕ) : Bool :=
  match (packedRow i).codes[j]?, (frozenRow i).band.hi with
  | some c, some h => t.check blocks (frozenRow i).band h (rowStep i c)
  | _, _ => false

theorem CapTree.paid (t : CapTree) {blocks : List (ℕ × ℕ)} (caps : CapTable blocks)
    (i : Fin 38) (j : ℕ) (ok : t.atIndex blocks i j = true) : PaidIndex i j := by
  intro c he n hn hc
  unfold CapTree.atIndex at ok
  cases hb : (frozenRow i).band.hi with
  | none => simp [he,hb] at ok
  | some h =>
    have tab := lowTableChecks (frozenRow i) (List.getElem_mem ..)
    have hk := (G21.band_geometry _ n hn hc tab.1 (verifiedDegree _ _ tab.2.1)).1
    apply wheelCount_paid (t.job caps hb (by simpa [he,hb] using ok)) n hn hc hk
    intro q hq
    exact cell_outer_domain _ _ n q c (frozen_check i) (List.mem_of_getElem? he) hk hq.1 hq.2

end LegendreP2.Proofs.H25.FutureWheel37Cap
