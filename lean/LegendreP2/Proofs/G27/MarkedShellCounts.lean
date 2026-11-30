import LegendreP2.Proofs.G27.ClosedHalfBox
import LegendreP2.Proofs.G27.RootShellCounts
import LegendreP2.Proofs.G27.MarkedFourier
import LegendreP2.Proofs.G27.TightBaseFromLayers

/-! S7 FOURIER_PROOF §§2,4. Count the prime axis of any occupied
marked Fourier shell and count the whole coarse prime block for the
small-denominator tail. Both estimates apply to arbitrary subsets. -/
noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

def markedRecipCap (i : Fin 15) : ℝ :=
  Real.log (markedBlockHi i:ℝ) - Real.log (markedBlockLo i:ℝ) +
    2*(tightKnotErr (markedBlockLo i):ℝ)

def markedLogLo (i : Fin 15) : ℝ := (13/25)*339*(markedBlockLo i:ℝ)
def markedLogHi (i : Fin 15) : ℝ := (13/25)*339*(markedBlockHi i:ℝ)
def markedLogHalf (i : Fin 15) : ℝ := markedLogLo i - Real.log 2

private theorem endpoints (i : Fin 15) :
    7/100 ≤ markedBlockLo i ∧ markedBlockLo i ≤ markedBlockHi i ∧
      tightKnotErr (markedBlockHi i) ≤ tightKnotErr (markedBlockLo i) :=
  (of_decide_eq_true (by decide +kernel : decide (∀ k : Fin 15,
    7/100 ≤ markedBlockLo k ∧ markedBlockLo k ≤ markedBlockHi k ∧
    tightKnotErr (markedBlockHi k) ≤ tightKnotErr (markedBlockLo k)) = true)) i

private theorem logCutLower (n : ℕ) (hc : tightRow.Contains (logX n))
    (a : ℚ) (ha : 0 ≤ a) :
    (13/25)*339*(a:ℝ) ≤ Real.log (tightRow.cut n a) := by
  have hL : 339 ≤ logX n := by
    simpa only [show tightRow.lo=339 by rfl,Rat.cast_ofNat] using hc.1
  rw [tight_cut_at, Real.log_exp]
  linarith only [mul_le_mul_of_nonneg_right hL (Rat.cast_nonneg (K:=ℝ) |>.mpr ha)]

private theorem recip_slice (pe : LegendreInputs.PrimeEstimates) (n : ℕ)
    (hc : tightRow.Contains (logX n)) (i : Fin 15) (P : Finset ℕ) (v : ℝ)
    (hv : 0 < v) (hP : P ⊆ markedBlockPrimes i n) (htop : ∀ p ∈ P, (p:ℝ) ≤ v) :
    (P.card:ℝ)/v ≤ markedRecipCap i := by
  classical
  let lo := markedBlockLo i
  let hi := markedBlockHi i
  let A := LegendreInputs.primesLT (tightRow.cut n lo)
  let B := LegendreInputs.primesLT (tightRow.cut n hi)
  have memLT (z : ℝ) (p : ℕ) : p ∈ LegendreInputs.primesLT z ↔
      p.Prime ∧ (p:ℝ)<z := by
    simp only [LegendreInputs.primesLT,Nat.mem_primesBelow,Nat.lt_ceil,and_comm]
  have hpr (p : ℕ) (h : p ∈ P) :
      p.Prime ∧ tightRow.cut n lo ≤ (p:ℝ) ∧ (p:ℝ) < tightRow.cut n hi := by
    obtain ⟨hp,hg⟩ := mem_filter.mp (hP h)
    obtain ⟨hl,hr⟩ := markedPrime_between n p hp hc
    rw [hg] at hl hr
    exact ⟨(Nat.mem_primesBelow.mp (mem_filter.mp hp).1).2,hl,hr⟩
  obtain ⟨hlo,hhi,herr⟩ := endpoints i
  have hL : 0 ≤ logX n := by
    have hl := hc.1
    rw [show tightRow.lo=339 by rfl,Rat.cast_ofNat] at hl
    linarith
  have hcut : tightRow.cut n lo ≤ tightRow.cut n hi := by
    rw [tight_cut_at,tight_cut_at]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hhi) (by norm_num : (0:ℝ) ≤ 13/25)) hL)
  have hdis : Disjoint P A := disjoint_left.mpr fun p hp ha =>
    (not_lt_of_ge (hpr p hp).2.1) ((memLT _ _).mp ha).2
  have hsub : P ∪ A ⊆ B := by
    intro p h
    apply (memLT _ _).mpr
    obtain h | h := mem_union.mp h
    · exact ⟨(hpr p h).1,(hpr p h).2.2⟩
    · obtain ⟨h',hl'⟩ := (memLT _ _).mp h
      exact ⟨h', hl'.trans_le hcut⟩
  have hs := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p:ℝ)⁻¹) hsub
    (fun p _ _ => by positivity)
  rw [sum_union hdis] at hs
  have card : (P.card:ℝ)/v ≤ ∑ p ∈ P,(p:ℝ)⁻¹ := by
    calc
      _ = ∑ _p ∈ P,v⁻¹ := by simp [div_eq_mul_inv]
      _ ≤ _ := sum_le_sum fun p hp => inv_anti₀ (by exact_mod_cast (hpr p hp).1.pos) (htop _ hp)
  have diff : (P.card:ℝ)/v ≤ tightPrefix n hi-tightPrefix n lo := by
    change _ ≤ (∑ p ∈ B,(p:ℝ)⁻¹) - ∑ p ∈ A,(p:ℝ)⁻¹
    linarith only [hs,card]
  have loErr := (abs_le.mp (tightKnot_sound pe n hc lo hlo)).1
  have hiErr := (abs_le.mp (tightKnot_sound pe n hc hi (hlo.trans hhi))).2
  change _ ≤ Real.log (hi:ℝ)-Real.log (lo:ℝ)+2*(tightKnotErr lo:ℝ)
  have he : (tightKnotErr hi:ℝ) ≤ (tightKnotErr lo:ℝ) := Rat.cast_le.mpr herr
  linarith only [diff,loErr,hiErr,he]

/-- The cost of truncating all small denominator shells uses the number
of original primes once over the whole coarse block. -/
theorem markedWholeCount (pe : LegendreInputs.PrimeEstimates) (i : Fin 15) (n : ℕ)
    (hc : tightRow.Contains (logX n)) :
    ((markedBlockPrimes i n).card:ℝ)/markedPrimeTop i n ≤
      min (markedRecipCap i) ((63/50)/markedLogHi i) := by
  let V := markedPrimeTop i n
  let J := markedBlockPrimes i n
  have hV : 0 < V := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hp (p : ℕ) (h : p ∈ J) : p.Prime ∧ (p:ℝ) ≤ V := by
    obtain ⟨ha,hg⟩ := mem_filter.mp h
    have hr := (markedPrime_between n p ha hc).2
    rw [hg] at hr
    exact ⟨(Nat.mem_primesBelow.mp (mem_filter.mp ha).1).2,hr.le⟩
  have hs : J ⊆ Nat.primesLE ⌊V⌋₊ := fun p h =>
    Nat.mem_primesLE.mpr ⟨Nat.le_floor (hp p h).2,(hp p h).1⟩
  have hπ := card_le_card hs
  rw [Nat.primesLE_card_eq_primeCounting] at hπ
  obtain ⟨lo,hi,_⟩ := endpoints i
  have ha : (0:ℚ) < markedBlockHi i := lt_of_lt_of_le (by norm_num) (lo.trans hi)
  have lb := logCutLower n hc (markedBlockHi i) ha.le
  change markedLogHi i ≤ Real.log V at lb
  have lb0 : 0 < markedLogHi i := by
    unfold markedLogHi
    exact mul_pos (by norm_num) (Rat.cast_pos.mpr ha)
  have h1 : 1 < V := (Real.log_pos_iff hV.le).mp (lb0.trans_le lb)
  apply le_min (recip_slice pe n hc i J V hV (fun _ h => h) (fun p h => (hp p h).2))
  have cnt := (show (J.card:ℝ) ≤ (Nat.primeCounting ⌊V⌋₊:ℝ) by exact_mod_cast hπ).trans (pe.count V h1).le
  change (J.card:ℝ)/V ≤ _
  calc
    _ ≤ ((63/50)*V/Real.log V)/V := div_le_div_of_nonneg_right cnt hV.le
    _ = (63/50)/Real.log V := by field_simp [ne_of_gt hV]
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) lb0 lb

/-- The shell cap takes the minimum of odd density, whole-block
reciprocal mass and, when available, the right-closed half-box estimate. -/
def markedShellDensity (i : Fin 15) : ℝ :=
  let b := markedLogHalf i
  let rho := min (33/128) (markedRecipCap i)
  if 23 ≤ b then min rho (1/(2*b)+(42/100)/b^3) else rho

def markedCountRate (i : Fin 15) : ℚ :=
  if 9 ≤ i.val ∧ i.val < 14 then
    let a := (13/25)*339*markedBlockLo i-7/10
    1/(2*a)+(42/100)/a^3
  else (tightLogBox (markedBlockHi i/markedBlockLo i)).hi + 2*tightKnotErr (markedBlockLo i)

theorem markedCountRate_bound (i : Fin 15) :
    markedShellDensity i ≤ (markedCountRate i:ℝ) := by
  have hpos : (0:ℚ) < markedBlockLo i := lt_of_lt_of_le (by norm_num) (endpoints i).1
  have hpos' := hpos.trans_le (endpoints i).2.1
  by_cases h : 9 ≤ i.val ∧ i.val < 14
  · let a : ℚ := (13/25)*339*markedBlockLo i-7/10
    have ha : 23 ≤ a :=
      (show ∀ k : Fin 15, (9 ≤ k.val ∧ k.val < 14) →
        (23:ℚ) ≤ (13/25)*339*markedBlockLo k-7/10 by decide +kernel) i h
    have hcast : (a:ℝ) = markedLogLo i - 7/10 := by simp [a, markedLogLo]
    have hb : (a:ℝ) ≤ markedLogHalf i := by
      rw [hcast, markedLogHalf]
      linarith only [Real.log_two_lt_d9]
    have ha' : (23:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
    have hb' := ha'.trans hb
    unfold markedShellDensity
    rw [if_pos hb',markedCountRate,if_pos h]
    change min _ _ ≤ ((1/(2*a)+(42/100)/a^3:ℚ):ℝ)
    push_cast
    apply (min_le_right ..).trans
    apply add_le_add
    · exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith only [hb])
    · apply div_le_div_of_nonneg_left (by norm_num) (pow_pos (by linarith) 3)
      exact pow_le_pow_left₀ (by linarith) hb 3
  · have hlog := (tightLogBox_sound (div_pos hpos' hpos)).2
    rw [Rat.cast_div,Real.log_div (Rat.cast_ne_zero.mpr hpos'.ne') (Rat.cast_ne_zero.mpr hpos.ne')] at hlog
    have hmass : markedRecipCap i ≤ (markedCountRate i:ℝ) := by
      simp only [markedCountRate,h,ite_false,markedRecipCap,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat]
      exact add_le_add hlog le_rfl
    by_cases h23 : 23 ≤ markedLogHalf i
    · rw [markedShellDensity, if_pos h23]
      exact ((min_le_left ..).trans (min_le_right ..)).trans hmass
    · rw [markedShellDensity, if_neg h23]
      exact (min_le_right ..).trans hmass

theorem markedShellCount (pe : LegendreInputs.PrimeEstimates) (i : Fin 15) (n : ℕ)
    (hc : tightRow.Contains (logX n)) (j : ℕ) (hj : j ∈ markedShells i n) :
    let V := denTop (markedPrimeTop i n) j
    let P := denSlice (markedBlockPrimes i n) (markedPrimeTop i n) j
    (P.card:ℝ) ≤ V * markedShellDensity i := by
  dsimp only
  let V := denTop (markedPrimeTop i n) j
  let P := denSlice (markedBlockPrimes i n) (markedPrimeTop i n) j
  obtain ⟨p,hp,hj'⟩ := mem_image.mp hj
  have hpP : p ∈ P := mem_filter.mpr ⟨hp,hj'⟩
  have hP (q : ℕ) (hq : q ∈ P) : q.Prime ∧ V/2 < (q:ℝ) ∧ (q:ℝ) ≤ V := by
    obtain ⟨hJ,hj⟩ := mem_filter.mp hq
    obtain ⟨haxis,hgroup⟩ := mem_filter.mp hJ
    have hPrime := (Nat.mem_primesBelow.mp (mem_filter.mp haxis).1).2
    have hr := (markedPrime_between n q haxis hc).2
    rw [hgroup] at hr
    have hspec := denShell_spec hPrime.pos hr.le
    change denTop (markedPrimeTop i n) (denShell (markedPrimeTop i n) q)/2 < (q:ℝ) ∧
      (q:ℝ) ≤ denTop (markedPrimeTop i n) (denShell (markedPrimeTop i n) q) at hspec
    rw [hj] at hspec
    exact ⟨hPrime,hspec⟩
  have hV : 0 < V := (Nat.cast_pos.mpr (hP p hpP).1.pos).trans_le (hP p hpP).2.2
  obtain ⟨hq,hg⟩ := mem_filter.mp hp
  have hlp := (markedPrime_between n p hq hc).1
  rw [hg] at hlp
  have lowToV := hlp.trans (hP p hpP).2.2
  have hlo : (7/100:ℚ) ≤ markedBlockLo i := (endpoints i).1
  have lb := (logCutLower n hc _ ((by norm_num : (0:ℚ) ≤ 7/100).trans hlo)).trans
    (Real.log_le_log (Real.rpow_pos_of_pos (Real.exp_pos _) _) lowToV)
  change markedLogLo i ≤ Real.log V at lb
  have h7 : 7 ≤ markedLogLo i := by
    unfold markedLogLo
    have hr : (7/100:ℝ) ≤ (markedBlockLo i:ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hlo
    linarith only [hr]
  have V128 : 128 ≤ V := by
    calc
      (128:ℝ) = 2^7 := by norm_num
      _ ≤ (Real.exp 1)^7 := pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _
      _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ V := (Real.exp_le_exp.mpr (h7.trans lb)).trans_eq (Real.exp_log hV)
  have rho := recip_slice pe n hc i P V hV (fun _ h => (mem_filter.mp h).1) (fun q h => (hP q h).2.2)
  have ha := (show (P.card:ℝ) ≤ ((oddAxis V).card:ℝ) by
    exact_mod_cast (card_le_card (fun q hq => (marked_shell_axis i n hc j q hq).2) :
      P.card ≤ (oddAxis V).card)).trans (oddAxis_density V128)
  have hb : markedLogHalf i ≤ Real.log (V/2) := by
    rw [Real.log_div (ne_of_gt hV) (by norm_num)]
    exact sub_le_sub_right lb _
  suffices H : (P.card:ℝ)/V ≤ markedShellDensity i by
    simpa only [mul_comm] using (div_le_iff₀ hV).mp H
  have hord : (P.card:ℝ)/V ≤ 33/128 := (div_le_iff₀ hV).mpr ha
  by_cases h23 : 23 ≤ markedLogHalf i
  · rw [markedShellDensity, if_pos h23]
    exact le_min (le_min hord rho) ((div_le_iff₀ hV).mpr (by
      simpa only [mul_comm] using halfBoxClosed pe.halfBox hV h23 hb P hP))
  · rw [markedShellDensity, if_neg h23]
    exact le_min hord rho

end LegendreP2.Proofs.G27
