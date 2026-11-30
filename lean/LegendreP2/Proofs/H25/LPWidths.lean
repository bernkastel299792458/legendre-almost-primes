import LegendreP2.Proofs.H25.RowAssembly
import LegendreP2.Proofs.G25.WheelRange

/-! S9 §5, S8 FINITE8 translated LP blocks. Each increasing block width covers
the real widths above its predecessor. The frozen-cell budget is checked at the
lower endpoint. Only the shared integer count table is an input. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25 LegendreP2.Interval

def lpPeriod : ℕ := 2*3*5*7*11*13*17*19*23*29*31*37*41*43*47*53*59*61

def lpChain (price fee high : ℚ) : ℚ → List (ℕ × ℕ) → Bool
  | _, [] => false
  | low, c :: cs => decide (price*c.2 ≤ fee*low) &&
      (decide (high ≤ (c.1:ℚ)) || lpChain price fee high c.1 cs)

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

structure LPWidthJob where
  index : ℕ
  first : ℕ
  count : ℕ
  lo : ℚ
  hi : ℚ

def LPWidthJob.blocks (w : LPWidthJob) (table : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (table.drop w.first).take w.count

def lpAmp (r : BandRow) (e : AbelStep) : ℚ :=
  r.U-r.V-min (r.U-r.V) (min (e.lo-r.V) (r.curve*9*(r.U-1/3)*e.lo^2))

def LPWidthJob.check (w : LPWidthJob) (table : List (ℕ × ℕ)) (r : BandRow)
    (hi : ℚ) (e : AbelStep) : Bool :=
  decide (0 < r.lo ∧ 0 < r.tau ∧ 0 < r.delta ∧ r.delta < 1 ∧
    0 ≤ r.a ∧ 0 ≤ e.lo ∧ e.lo ≤ e.hi ∧ 0 ≤ 1/2-r.tau*e.hi ∧
    0 ≤ r.curve*9*(r.U-1/3) ∧ 0 ≤ e.height ∧
    61 < (expPoint 16 (r.tau*r.a*r.lo)).lo ∧
    w.lo ≤ (profileWidths r hi e).lo ∧ (profileWidths r hi e).hi ≤ w.hi) &&
    lpChain (lpAmp r e*r.tau*hi) e.height w.hi w.lo (w.blocks table)

def LPCounts (table : List (ℕ × ℕ)) : Prop :=
  ∀ c ∈ table, ∀ s, wheelCount lpPeriod s c.1 ≤ c.2

theorem LPWidthJob.wheel (w : LPWidthJob) {table : List (ℕ × ℕ)} (counts : LPCounts table)
    {r : BandRow} {hi : ℚ} {e : AbelStep} (hh : r.hi = some hi)
    (ok : w.check table r hi e = true) : WheelCountJob r e := by
  simp only [LPWidthJob.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hl,ht,hd,hd1,ha,he0,he,hx,hm,hfee,hcut,hlo,hhi⟩,hchain⟩ := ok
  intro n hn hc q mem
  let ell := (r.tau:ℝ)*logX n
  let x := (1-(r.delta:ℝ))*(2*n)/q
  have pos := Rat.cast_pos (K := ℝ) |>.mpr ht
  have hell : 0 < ell := mul_pos pos ((Rat.cast_pos.mpr hl).trans_le hc.1)
  have hEll : ell ≤ (r.tau:ℝ)*hi := mul_le_mul_of_nonneg_left
    (hc.2 hi (by simp [hh])) pos.le
  have hq := (Nat.prime_of_mem_primesBelow (show q ∈ Nat.primesBelow _ from mem.1)).pos
  have hg := profileWidth_bounds r hi e n q hn hc hh ht hd1 he hx mem
  obtain ⟨p,hp,hlen,hpr⟩ := chain_sound hfee x (hg.2.trans (Rat.cast_le.mpr hhi))
    (w.blocks table) w.lo ((Rat.cast_le.mpr hlo).trans hg.1) hchain
  have hp' : p ∈ table := List.mem_of_mem_drop (List.mem_of_mem_take hp)
  have hz : (61:ℝ) < (r.kernel n).z := by
    have h' := ((Rat.cast_lt (K := ℝ)).mpr hcut).trans_le (expPoint_sound 16 _).1
    push_cast at h'
    change _ < r.cut n r.a
    rw [cut_exponential,mul_right_comm]
    exact h'.trans_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc.1
      (mul_nonneg pos.le (Rat.cast_nonneg.mpr ha))))
  have factors : ∀ t ∈ lpPeriod.primeFactors, t ≤ 61 := by decide +kernel
  have mass := quotientMass_le_shifted_wheel r n q lpPeriod p.1 p.2 (r.kernel n).z
    hn hq (by decide) (Rat.cast_pos.mpr hd) ((div_le_iff₀ (Nat.cast_pos.mpr hq)).mp hlen)
    (fun t ht => (show (t:ℝ) ≤ 61 by exact_mod_cast factors t ht).trans_lt hz) (counts p hp')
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

def LPWidthJob.atIndex (w : LPWidthJob) (table : List (ℕ × ℕ)) (i : Fin 38) : Bool :=
  match (packedRow i).codes[w.index]?, (frozenRow i).band.hi with
  | some c, some h => w.check table (frozenRow i).band h (rowStep i c)
  | _, _ => false

theorem LPWidthJob.paid (w : LPWidthJob) {table : List (ℕ × ℕ)} (counts : LPCounts table)
    (i : Fin 38) (ok : w.atIndex table i = true) : PaidIndex i w.index := by
  intro c he n hn hc
  unfold LPWidthJob.atIndex at ok
  cases hb : (frozenRow i).band.hi with
  | none => simp [he,hb] at ok
  | some h =>
    have tab := lowTableChecks (frozenRow i) (List.getElem_mem ..)
    have hk := (G21.band_geometry _ n hn hc tab.1 (verifiedDegree _ _ tab.2.1)).1
    apply wheelCount_paid (w.wheel counts hb (by simpa [he,hb] using ok)) n hn hc hk
    intro q hq
    exact cell_outer_domain _ _ n q c (frozen_check i) (List.mem_of_getElem? he) hk hq.1 hq.2

end LegendreP2.Proofs.H25
