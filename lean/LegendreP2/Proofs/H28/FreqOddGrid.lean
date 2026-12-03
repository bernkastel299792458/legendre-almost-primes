import LegendreP2.Proofs.H28.FreqOddBox
import LegendreP2.Proofs.G28.TightOddSpectrum

/-! S7 F-ROS. Construct the spatial partition and all reweighted frequency
majorants in OddACJob. This leaves a scalar inequality on the dyadic
indices that actually occur and the given integer truncation order. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 Finset
noncomputable section

def gridModuli (z Y : ℝ) := (oddModuli z).filter
  (fun d => 128 ≤ d ∧ oddAxisCoeff 463181 z Y d ≠ 0)

def gridIndices (Q : Finset ℕ) (T z Y : ℝ) :=
  (Q.image (oddBin T)) ×ˢ ((gridModuli z Y).image (oddBin (0.10331*Y)))

def gridFee (outer : Bool) (U V d L X H α : ℝ) (k : ℕ) : ℝ :=
  let η : ℝ := 33/128
  if outer then α*oddFrequencyRate U V d η η L (k*X) (k*(X+H))
  else α*oddFrequencyRate V U η d η L (k*X) (k*(X+H))

def oddGridCharge (Q : Finset ℕ) (x₁ z Y : ℝ) (spec : OddSpectrum)
    (d L X H α : ℝ) : ℝ :=
  ∑ ij ∈ gridIndices Q (Real.exp x₁) z Y,
    let U := oddBoxTop (Real.exp x₁) ij.1
    let V := oddBoxTop (0.10331*Y) ij.2
    2*∑ k ∈ Icc 1 spec.order,
      gridFee spec.primeOuter U V d L X H α k * hardPrice spec.order k H ((U/2)*(V/2))

private theorem oddLocation {U : ℝ} {n : ℕ} (hU : 0 ≤ U) (mem : n ∈ oddAxis U) :
    U/2 < n ∧ (n : ℝ) ≤ U := by
  obtain ⟨l,r⟩ := mem_Ioc.mp (mem_filter.mp mem).1
  exact ⟨(Nat.floor_lt (by positivity)).mp l, (Nat.le_floor_iff hU).mp r⟩

/-- Pointwise-in-n form of the F-ROS checker. Its last input is the
scalar Fourier tariff on the explicit grid. -/
theorem oddGridAt (h : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (r : BandRow) (j : OuterBlock) (lev cut : ℚ) (v : OddSpectrum) (n : ℕ)
    (hn : 1 ≤ n) (x₀ x₁ y s L α : ℝ)
    (low : r.cut n j.lo = Real.exp x₀) (high : r.cut n j.hi = Real.exp x₁)
    (xy : x₀ ≤ x₁) (hy : 23 ≤ y) (y0 : y ≤ x₀)
    (hs : 23 ≤ s) (sl : s ≤ x₀ - Real.log 2) (hY : 100 ≤ r.cut n lev)
    (lengthQ : 1 + x₁ ≤ L) (lengthD : 1 + Real.log (0.10331*r.cut n lev) ≤ L)
    (pa : 0 < α) (aw : ∀ q ∈ blockPrimes r n j, |(r.kernel n).W-(r.kernel n).w q| ≤ α)
    (budget : oddGridCharge (blockPrimes r n j) x₁ (r.cut n cut) (r.cut n lev) v
        (oddPrimeDensity x₀ x₁ s y) L ((n:ℝ)^2/2) n α ≤ r.unitMass n*v.ac) :
    ∃ (N : ℕ) (box : Fin N → FourierBox) (fee : Fin N → ℕ → ℝ),
      (∀ F : ℕ → ℕ → ℝ, (∀ q d, oddAxisCoeff 463181 (r.cut n cut) (r.cut n lev) d = 0 →
          F q d = 0) →
        (∑ q ∈ blockPrimes r n j, ∑ d ∈ (oddModuli (r.cut n cut)).filter (128 ≤ ·), F q d) =
        ∑ i : Fin N, ∑ q ∈ (box i).left, ∑ d ∈ (box i).right, F q d) ∧
      (∀ i, if v.primeOuter then
        FrequencyMajorant (box i).left (box i).right (fun q => |(r.kernel n).W-(r.kernel n).w q|)
          (fun d => |oddAxisCoeff 463181 (r.cut n cut) (r.cut n lev) d|) ((n:ℝ)^2/2) n (fee i)
        else FrequencyMajorant (box i).right (box i).left
          (fun d => |oddAxisCoeff 463181 (r.cut n cut) (r.cut n lev) d|)
          (fun q => |(r.kernel n).W-(r.kernel n).w q|) ((n:ℝ)^2/2) n (fee i)) ∧
      (∑ i : Fin N, 2*∑ k ∈ Icc 1 v.order, fee i k * hardPrice v.order k n
        ((box i).u₀*(box i).v₀)) ≤ r.unitMass n*v.ac := by
  classical
  let Q := blockPrimes r n j
  let z := r.cut n cut
  let Y := r.cut n lev
  let T := Real.exp x₁
  let B := 0.10331*Y
  let M := gridModuli z Y
  let ids := gridIndices Q T z Y
  let U (ij : ℕ × ℕ) := oddBoxTop T ij.1
  let V (ij : ℕ × ℕ) := oddBoxTop B ij.2
  let I (ij : ℕ × ℕ) := oddFiber Q T ij.1
  let J (ij : ℕ × ℕ) := oddFiber M B ij.2
  have qbound (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ Real.exp x₀ ≤ q ∧ (q:ℝ) < T := by
    obtain ⟨p, l⟩ := mem_filter.mp hq
    rw [high] at p
    rw [low] at l
    obtain ⟨lt, prime⟩ := Nat.mem_primesBelow.mp p
    exact ⟨prime,l,Nat.lt_ceil.mp lt⟩
  have large : (128:ℝ) ≤ Real.exp x₀ := by
    apply (by interval_cert 16 6 : (128:ℝ) < Real.exp 6).le.trans
    exact Real.exp_le_exp.mpr (by linarith)
  have qodd (q : ℕ) (hq : q ∈ Q) : Odd q ∧ (q:ℝ) ≤ T := by
    obtain ⟨hp, l, hi⟩ := qbound q hq
    exact ⟨hp.odd_of_ne_two (by intro eq; subst q; norm_num at l; linarith), hi.le⟩
  have axes (ij : ℕ × ℕ) : I ij ⊆ oddAxis (U ij) ∧ J ij ⊆ oddAxis (V ij) :=
    oddDyadic_axes rs T z Y hY Q qodd ij.1 ij.2
  have yp : 0 < Y := by dsimp [Y]; linarith only [hY]
  have bp : 0 < B := by dsimp [B]; positivity
  have pu (ij : ℕ × ℕ) : 0 < U ij := div_pos (Real.exp_pos _) (by positivity)
  have pv (ij : ℕ × ℕ) : 0 < V ij := div_pos bp (by positivity)
  let rect (ij : ℕ × ℕ) : FourierBox :=
    ⟨I ij,J ij,U ij/2,U ij,V ij/2,V ij,div_pos (pu ij) (by norm_num),div_pos (pv ij) (by norm_num),
      by linarith [pu ij],by linarith [pv ij],
      fun q hq => let loc := oddLocation (pu ij).le ((axes ij).1 hq); ⟨loc.1.le,loc.2⟩,
      fun d hd => let loc := oddLocation (pv ij).le ((axes ij).2 hd); ⟨loc.1.le,loc.2⟩⟩
  let fee (ij : ℕ × ℕ) := gridFee v.primeOuter (U ij) (V ij) (oddPrimeDensity x₀ x₁ s y)
    L ((n:ℝ)^2/2) n α
  let e : Fin (Fintype.card ↥ids) ≃ ↥ids := (Fintype.equivFin _).symm
  have reindex (g : ℕ × ℕ → ℝ) :
      (∑ i : Fin (Fintype.card ↥ids), g (e i).val) = ∑ ij ∈ ids, g ij := by
    rw [show (∑ i : Fin (Fintype.card ↥ids), g (e i).val) =
      ∑ ij : ↥ids, g ij.val from e.sum_comp (fun ij => g ij.val)]
    exact Finset.sum_coe_sort ids g
  refine ⟨_,fun i => rect (e i).val,fun i => fee (e i).val,?_,?_,?_⟩
  · intro F vanish
    change _ = ∑ i, ∑ q ∈ I (e i).val, ∑ d ∈ J (e i).val, F q d
    rw [reindex (fun ij => ∑ q ∈ I ij, ∑ d ∈ J ij, F q d)]
    exact oddDyadic_partition Q T z Y F vanish
  · intro i
    let ij := (e i).val
    have hm : ij ∈ ids := (e i).property
    obtain ⟨hleft, hright⟩ := mem_product.mp hm
    obtain ⟨q, hq, eq⟩ := mem_image.mp hleft
    obtain ⟨t, ht, et⟩ := mem_image.mp hright
    have qin : q ∈ I ij := mem_filter.mpr ⟨hq,eq⟩
    have din : t ∈ J ij := mem_filter.mpr ⟨ht,et⟩
    have lower := (qbound _ hq).2.1.trans (oddLocation (pu ij).le ((axes ij).1 qin)).2
    have vl : 128 ≤ V ij := (show (128:ℝ) ≤ t by exact_mod_cast (mem_filter.mp ht).2.1).trans
      (oddLocation (pv ij).le ((axes ij).2 din)).2
    have tier := sl.trans (show x₀-Real.log 2 ≤ Real.log (U ij/2) by
      rw [Real.log_div (pu ij).ne' (by norm_num)]
      linarith [Real.log_exp x₀, Real.log_le_log (Real.exp_pos _) lower])
    have htq : U ij ≤ T := div_le_self (Real.exp_pos _).le (by exact one_le_pow₀ (by norm_num))
    have htd : V ij ≤ B := div_le_self bp.le (by exact one_le_pow₀ (by norm_num))
    have len : 1 + Real.log (if v.primeOuter then V ij else U ij) ≤ L := by
      split
      · exact (add_le_add_right (Real.log_le_log (pv ij) htd) _).trans lengthD
      · have le := Real.log_le_log (pu ij) htq
        dsimp only [T] at le
        rw [Real.log_exp] at le
        linarith
    have freq := oddBox_frequency_paid f h (I ij) (J ij) (U ij) (V ij) x₀ x₁ s y
      ((n:ℝ)^2/2) n L α (fun q => (r.kernel n).W-(r.kernel n).w q) (oddAxisCoeff 463181 z Y)
      v.primeOuter (large.trans lower) vl (div_pos (pow_pos (Nat.cast_pos.mpr hn) 2) (by norm_num))
      (axes ij).1 (axes ij).2 xy hy y0 hs tier
      (fun q hq => qbound _ (mem_filter.mp hq).1) pa
      (fun q hq => aw _ (mem_filter.mp hq).1) (fun d _ => oddMeanCoeff_abs_le ..) len
    cases dir : v.primeOuter <;>
      simp only [rect,fee,ij,dir,Bool.false_eq_true,ite_false,ite_true] at freq ⊢
    all_goals
      intro k hk t ht a b ha hb
      simpa only [gridFee,Bool.false_eq_true,ite_false,ite_true] using freq k hk t ht a b ha hb
  · change (∑ i, 2*∑ k ∈ Icc 1 v.order, fee (e i).val k *
      hardPrice v.order k n ((U (e i).val/2)*(V (e i).val/2))) ≤ _
    rw [reindex (fun ij => 2*∑ k ∈ Icc 1 v.order, fee ij k *
        hardPrice v.order k n ((U ij/2)*(V ij/2)))]
    exact budget

#print axioms oddGridAt
end
end LegendreP2.Proofs.H28
