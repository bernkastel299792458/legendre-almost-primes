import LegendreP2.Proofs.G25.PositiveDomain

/-! L7, S9 smooth9_proof: apply the mixed Rosser boundary and its tail on
each actual window, at the right edge of every marked cell (zero for the
root). Only the row-independent layer-64 norm and finite layer prices
still enter the boundary estimate. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton
noncomputable section

private theorem hybridLevels : ∀ i : Fin 7,
    let r := (hybridRow i).band
    0 < r.tau ∧ 0 < r.lo ∧ 3*r.tau*r.b ≤ 1/2 := by decide +kernel

/-- The true sieve axis is log Z on all seven rows. The same hypotheses
put the lower tree inside the supported level for R25 and R23. -/
theorem hybridLevelDomain (i : Fin 7) (n : ℕ) (hc : (hybridRow i).band.Contains (logX n))
    (t : ℝ) (ht : t ≤ ((hybridRow i).band.b : ℝ)) :
    let r := (hybridRow i).band
    let Z := (r.kernel n).Z
    let Y := Real.exp ((1/2-(r.tau:ℝ)*t)*logX n)
    463181 < Z ∧ 100000 < Y ∧ Z ≤ Real.sqrt Y ∧ 2 ≤ Real.log Y / Real.log Z := by
  let r := (hybridRow i).band
  let Z := (r.kernel n).Z
  let Y := Real.exp ((1/2-(r.tau:ℝ)*t)*logX n)
  obtain ⟨hz,hy⟩ := hybridDomain i n hc t ht
  change 463181 < Z at hz
  change 100000 < Y at hy
  obtain ⟨htau,hlo,hlevel⟩ := hybridLevels i
  have htau' : 0 ≤ (r.tau : ℝ) := by exact_mod_cast htau.le
  have hL : 0 ≤ logX n := (by exact_mod_cast hlo.le : (0:ℝ) ≤ r.lo).trans hc.1
  have hlevel' : 3*(r.tau:ℝ)*r.b ≤ 1/2 := by
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using
      (Rat.cast_le (K := ℝ)).mpr hlevel
  have hlogZ : Real.log Z = (r.tau:ℝ)*r.b*logX n := by
    change Real.log ((Real.exp ((r.tau:ℝ)*logX n))^(r.b:ℝ)) = _
    rw [Real.log_rpow (Real.exp_pos _),Real.log_exp]
    ring
  have hpair : 2*Real.log Z ≤ Real.log Y := by
    rw [hlogZ]
    change 2*((r.tau:ℝ)*r.b*logX n) ≤ Real.log (Real.exp _)
    rw [Real.log_exp,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hL
    linarith only [hlevel',mul_le_mul_of_nonneg_left ht htau']
  have hZp : 0 < Z := by linarith only [hz]
  have hYp : 0 < Y := by linarith only [hy]
  refine ⟨hz,hy,?_,(le_div_iff₀ (Real.log_pos (by linarith only [hz] : 1 < Z))).mpr hpair⟩
  apply (Real.log_le_log_iff hZp (Real.sqrt_pos.mpr hYp)).mp
  rw [Real.log_sqrt hYp.le]
  linarith only [hpair]

/-- Full lower boundary estimate at an actual row/cell, including the
finite layer sum and the correct even geometric tail. -/
theorem hybridBoundary64 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (i : Fin 7) (n : ℕ) (hc : (hybridRow i).band.Contains (logX n)) (t : ℝ)
    (ht : t ≤ ((hybridRow i).band.b : ℝ)) (N : ℝ) (hN : 0 ≤ N)
    (h64 : ∀ u : ℝ, 2 ≤ u → lossLayer (100027/100000) 64 u ≤ N * rosserH u) :
    let r := (hybridRow i).band
    let Z := (r.kernel n).Z
    let Y := Real.exp ((1/2-(r.tau:ℝ)*t)*logX n)
    let s := Real.log Y / Real.log Z
    tagMean hybridC 463181 Z (fun tags => boundaryMass .lower (oddPrimes Z) tags Y) ≤
      oddEuler Z * (layerSum .lower (100027/100000) s 64 +
        N*rosserH s*(0.99:ℝ)^2/(1-0.99^2)) := by
  let r := (hybridRow i).band
  let Z := (r.kernel n).Z
  let Y := Real.exp ((1/2-(r.tau:ℝ)*t)*logX n)
  let s := Real.log Y / Real.log Z
  obtain ⟨hz,_,_,hs⟩ := hybridLevelDomain i n hc t ht
  change 463181 < Z at hz
  change 2 ≤ s at hs
  have htop : tagTop hybridC 463181 Z = Real.log Z := by
    simp only [tagTop,ite_eq_right hz.not_ge]
  have hrec := rs.record
  have havg := rs.averaged .lower hybridC 463181 Z Y (100027/100000)
    (by linarith only [hrec.1]) (by norm_num) (by linarith only [hz]) (by norm_num)
    (fun _ => rfl) (by simpa only [min_eq_left hz.le] using hrec.2)
    (by simpa only [ite_eq_right hz.not_ge] using rs.mixed pe.dim (tagTop hybridC 463181 Z))
    (by simpa only [htop,reduceCtorEq,ite_false] using hs)
  rw [htop] at havg
  have hprod : 0 ≤ oddEuler Z := by
    apply Finset.prod_nonneg
    intro p hp
    have h2 : 2 < p := (Finset.mem_filter.mp hp).2.2
    have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hp' |>.trans_eq (by norm_num))
  apply havg.trans
  apply mul_le_mul_of_nonneg_left _ hprod
  simpa only [eq_self,ite_true] using
    rs.tail .lower (100027/100000) s N (oddPrimes Z).card
      (by norm_num) (by simpa only [eq_self,ite_true] using hs) hN h64

end
end LegendreP2.Proofs.G25
