import LegendreP2.Proofs.G28.TagAverage
import LegendreP2.Proofs.G28.Odd
import LegendreP2.Proofs.G28.AnalyticWheel
import LegendreP2.Proofs.G28.Square
import LegendreP2.Proofs.G28.TightData
import LegendreP2.Interval.Tactic

/-! S5 ASSEMBLY §1 and S7 EXTENSION_PROOF §4. The odd upper tree pays the
primary sieve and all singleton marks at or above the effective sieve cut.
Below it, one copy of the prime is removed and the full mark remains.
This applies to the actual integer quotient at each fixed choice of tags. -/

namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton Finset
noncomputable section

def oddRemainingMarks (k : Skeleton.Greaves) (q : ℕ) (M : ℝ) (b : ℕ) : ℝ :=
  ∑ p ∈ primeBand b k.z M, k.w p * siftIndicator (b / p) q

private theorem sift_mono_cut (b : ℕ) {u v : ℝ} (huv : u ≤ v) :
    siftIndicator b v ≤ siftIndicator b u := by
  unfold siftIndicator
  split_ifs with hv hu hu
  all_goals norm_num
  exact hu fun p hp => huv.trans (hv p hp)

/-- Split the mark at any smaller cutoff. The high part also covers p²∣b. -/
theorem markCharge_le_cut (k : Skeleton.Greaves) (hk : k.Valid) (q b : ℕ)
    (hq : 0 < q) (hb : 0 < b) (hz : k.z ≤ q) (M : ℝ) (hM : M ≤ k.cut q) :
    markCharge k q b ≤ (k.W - k.w q) * siftIndicator b M + oddRemainingMarks k q M b := by
  classical
  have hC : 0 ≤ k.W - k.w q := sub_nonneg.mpr (min_le_left _ _)
  by_cases h : k.z ≤ M
  · have partition : primeBand b k.z (k.cut q) =
        primeBand b k.z M ∪ primeBand b M (k.cut q) := by
      ext p
      simp only [primeBand, mem_filter, mem_union]
      grind
    have disj : Disjoint (primeBand b k.z M) (primeBand b M (k.cut q)) := by
      apply disjoint_left.mpr
      intro p hp hp'
      exact (not_lt_of_ge (mem_filter.mp hp').2.1) (mem_filter.mp hp).2.2
    have buch : siftIndicator b M = siftIndicator b (k.cut q) +
        ∑ p ∈ primeBand b M (k.cut q), siftIndicator (b/p) p := by
      have eqI (a : ℕ) (u : ℝ) : LegendreP2.Greaves.I a u = siftIndicator a u := by
        unfold LegendreP2.Greaves.I LegendreP2.Greaves.Rough siftIndicator
        split_ifs <;> rfl
      simpa only [eqI, LegendreP2.Greaves.factorsBetween, primeBand] using
        LegendreP2.Greaves.buchstab hb hM
    have high : (∑ p ∈ primeBand b M (k.cut q), k.w p * siftIndicator (b/p) q) ≤
        ∑ p ∈ primeBand b M (k.cut q), (k.W-k.w q)*siftIndicator (b/p) p := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpf, hMp, hcut⟩ := mem_filter.mp hp
      have hw := twice_mark_weight_le k hk.base hk.balance p q
        (Nat.pos_of_mem_primeFactors hpf) hq (h.trans hMp) hcut
      have hpq := hcut.le.trans (max_le hz (min_le_left _ _))
      have hI : 0 ≤ siftIndicator (b/p) q := by unfold siftIndicator; split <;> norm_num
      apply (mul_le_mul_of_nonneg_right (by linarith only [hw, hC] : k.w p ≤ k.W-k.w q) hI).trans
      exact mul_le_mul_of_nonneg_left (sift_mono_cut (b/p) hpq) hC
    rw [markCharge, partition, sum_union disj, buch, mul_add, mul_sum, oddRemainingMarks]
    linarith only [high]
  · have hempty : primeBand b k.z M = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨_, hh, hh'⟩ := mem_filter.mp hp
      exact h (hh.trans hh'.le)
    simpa [oddRemainingMarks, hempty] using
      (markCharge_le_rough k hk.base hk.balance q b hq hz hb).trans
        (mul_le_mul_of_nonneg_left (sift_mono_cut b (le_of_not_ge h)) hC)

/-- For a rough quotient the upper tree is exactly one: its largest selected
prime cannot pass the strict first test. On other odd quotients use R1a. -/
theorem sift_le_oddTree (rosser : RosserAPI) (z Y M : ℝ) (t : ℕ → ℝ)
    (b : ℕ) (hb : 0 < b) (hM : 2 < M)
    (first : ∀ p ∈ oddPrimes z, M ≤ (p : ℝ) → Real.log Y ≤ 3*t p) :
    siftIndicator b M ≤ if Odd b then treeAt .upper (oddPrimes z) t Y b else 0 := by
  classical
  have hp (p : ℕ) (h : p ∈ oddPrimes z) : p.Prime := (mem_filter.mp h).2.1
  by_cases rough : ∀ p ∈ b.primeFactors, M ≤ (p : ℝ)
  · have ho : Odd b := by
      by_contra h
      have hd : 2 ∣ b := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h)
      exact hM.not_ge (rough _ (Nat.prime_two.mem_primeFactors hd hb.ne'))
    rw [siftIndicator, ite_eq_left rough, ite_eq_left ho]
    have he : treeAt .upper (oddPrimes z) t Y b = 1 := by
      unfold treeAt
      rw [Finset.sum_eq_single ∅]
      · simp [subsetCoeff, kept]
      · intro S hS hne
        obtain ⟨p, hpmem, hmax⟩ := Finset.exists_max_image S id (nonempty_iff_ne_empty.mpr hne)
        have hpz := mem_powerset.mp hS hpmem
        by_cases hd : (∏ a ∈ S, a) ∣ b
        · have hpb := (Finset.dvd_prod_of_mem id hpmem).trans hd
          have hlarge := first p hpz (rough p ((hp _ hpz).mem_primeFactors hpb hb.ne'))
          have hnil : S.filter (p < ·) = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro a ha
            exact (not_lt_of_ge (hmax a (mem_filter.mp ha).1)) (mem_filter.mp ha).2
          have hk : ¬ kept .upper t Y S := by
            intro hk
            have test := hk p hpmem
            rw [hnil] at test
            have ht : tested .upper ((∅ : Finset ℕ).card + 1) := ⟨0, rfl⟩
            exact (not_lt_of_ge hlarge) (by simpa using test ht)
          simp [hd, subsetCoeff, hk]
        · simp [hd]
      · simp
    rw [he]
  · rw [siftIndicator, ite_eq_right rough]
    split
    · have h := (rosser.pointwise (oddPrimes z) t Y b hp).2
      apply le_trans _ h
      unfold treeIndicator
      split <;> norm_num
    · rfl

private theorem residue_iff (m q d : ℕ) (hq : 0 < q) (hd : 0 < d) (hodd : Odd d) :
    m % (2*(q*d)) = q*d ↔ q ∣ m ∧ Odd (m/q) ∧ d ∣ m/q := by
  rw [odd_multiple_residue _ _ (Nat.mul_pos hq hd)]
  constructor
  · rintro ⟨k, rfl⟩
    rw [mul_assoc, Nat.mul_div_cancel_left _ hq]
    exact ⟨dvd_mul_right _ _, Nat.odd_mul.mpr ⟨hodd, ⟨k,rfl⟩⟩, dvd_mul_right _ _⟩
  · rintro ⟨hqm, ho, hdv⟩
    obtain ⟨b, hb⟩ := hdv
    rw [hb] at ho
    obtain ⟨k, hk⟩ := (Nat.odd_mul.mp ho).2
    refine ⟨k, ?_⟩
    calc
      _ = q*(m/q) := (Nat.mul_div_cancel' hqm).symm
      _ = _ := by rw [hb, hk, mul_assoc]

/-- The odd upper polynomial on an actual quotient, before averaging its
tags, splits into its exact density and the same signed window error. -/
theorem quotientOddTree_eq (r : BandRow) (n q : ℕ) (z Y : ℝ) (t : ℕ → ℝ) (hq : 0 < q) :
    quotientTotal r n q (fun b => if Odd b then treeAt .upper (oddPrimes z) t Y b else 0) =
      ((1-(r.delta : ℝ))*(2*n)/(2*(q:ℝ))) * densityMain .upper (oddPrimes z) t Y +
        oddTreeWindowError r n q z Y t := by
  classical
  let P := oddPrimes z
  let coeff := subsetCoeff .upper t Y
  let hit := fun (S : Finset ℕ) (m : ℕ) =>
    if m % (2*(q*(∏ p ∈ S, p))) = q*(∏ p ∈ S, p) then (1:ℝ) else 0
  have eval (m : ℕ) : (if q ∣ m then
      (if Odd (m/q) then treeAt .upper P t Y (m/q) else 0) else 0) =
      ∑ S ∈ P.powerset, coeff S * hit S m := by
    rw [treeAt]
    by_cases hqm : q ∣ m <;> by_cases ho : Odd (m/q)
    all_goals simp only [hqm, ho, ite_true, ite_false]
    all_goals try rw [← Finset.sum_const_zero (s := P.powerset)]
    all_goals
      apply sum_congr rfl
      intro S hS
      have hOdd (p : ℕ) (hp : p ∈ S) := (mem_filter.mp (mem_powerset.mp hS hp)).2
      have hprod : Odd (∏ p ∈ S, p) := Finset.prod_induction id Odd
        (fun _ _ => Odd.mul) (by decide) (fun p hp => (hOdd p hp).1.odd_of_ne_two (hOdd p hp).2.ne')
      have hp0 := Finset.prod_pos (fun p (hp : p ∈ S) => (hOdd p hp).1.pos)
      simp only [hit, residue_iff m q _ hq hp0 hprod, hqm, ho, true_and, false_and, ite_false, mul_zero]
      try split <;> simp [coeff]
  have tot : quotientTotal r n q (fun b => if Odd b then treeAt .upper P t Y b else 0) =
      ∑ S ∈ P.powerset, coeff S * weightedTotal n r.delta (hit S) := by
    unfold quotientTotal weightedTotal
    simp_rw [eval, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro S _
    simp only [Finset.mul_sum, mul_left_comm (coeff S)]
  rw [tot]
  unfold oddTreeWindowError densityMain
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro S _
  dsimp only [coeff, hit]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- S7's single-prime bound at fixed tags. The entire signed discrepancy
has coefficient W-w(q); the remaining pair contribution stays on m/(qp). -/
theorem outerCharge_fixedOddTree (rosser : RosserAPI) (r : BandRow) (n q : ℕ)
    (z Y M : ℝ) (t : ℕ → ℝ) (hk : (r.kernel n).Valid) (hq : 0 < q)
    (hzq : (r.kernel n).z ≤ q) (hM : 2 < M) (hcut : M ≤ (r.kernel n).cut q)
    (first : ∀ p ∈ oddPrimes z, M ≤ (p : ℝ) → Real.log Y ≤ 3*t p) :
    let k := r.kernel n
    outerCharge r n q ≤
      (k.W-k.w q) * (((1-(r.delta : ℝ))*(2*n)/(2*(q:ℝ))) *
        densityMain .upper (oddPrimes z) t Y + oddTreeWindowError r n q z Y t) +
      quotientTotal r n q (oddRemainingMarks k q M) := by
  dsimp only
  rw [← quotientOddTree_eq r n q z Y t hq]
  let k := r.kernel n
  let C := k.W - k.w q
  have hC : 0 ≤ C := sub_nonneg.mpr (min_le_left _ _)
  unfold outerCharge quotientTotal weightedTotal
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro m hm
  by_cases hd : q ∣ m
  · simp only [ite_eq_left hd]
    have hpos : 0 < m := (Nat.zero_le _).trans_lt (Finset.mem_Ioo.mp hm).1
    have hb := Nat.div_pos (Nat.le_of_dvd hpos hd) hq
    have h := (markCharge_le_cut k hk q (m/q) hq hb hzq M hcut).trans
      (add_le_add (mul_le_mul_of_nonneg_left (sift_le_oddTree rosser z Y M t (m/q) hb hM first) hC) le_rfl)
    have hw : 0 ≤ windowWeight n r.delta m := by
      simp only [windowWeight, ite_eq_left hm]
      split <;> positivity
    simpa only [mul_add, mul_left_comm (windowWeight n r.delta m) (k.W-k.w q)] using
      mul_le_mul_of_nonneg_left h hw
  · simp [hd]

open MeasureTheory

private theorem coefficient_sum_bounded (P : Finset ℕ) (Y : ℝ) (v : Finset ℕ → ℝ) :
    BoundedTagFn (fun t => ∑ S ∈ P.powerset, subsetCoeff .upper t Y S * v S) := by
  classical
  constructor
  · apply Finset.measurable_sum
    intro S _
    apply Measurable.mul _ measurable_const
    have hk : MeasurableSet {t | kept .upper t Y S} := by
      unfold kept
      simp only [Set.setOf_forall]
      apply MeasurableSet.iInter
      intro p
      apply MeasurableSet.iInter
      intro hp
      apply MeasurableSet.iInter
      intro ht
      apply measurableSet_lt _ measurable_const
      fun_prop
    exact Measurable.ite hk measurable_const measurable_const
  · refine ⟨∑ S ∈ P.powerset, ‖v S‖, fun t => (norm_sum_le ..).trans ?_⟩
    apply sum_le_sum
    intro S _
    unfold subsetCoeff
    split <;> simp [norm_mul]

private theorem affine_average (rosser : RosserAPI) (z : ℝ) {F G : (ℕ → ℝ) → ℝ}
    (hf : BoundedTagFn F) (hg : BoundedTagFn G) (a u v : ℝ)
    (lower : ∀ t, (∀ p ∈ oddPrimes z, Real.log p ≤ t p) → a ≤ u*F t + v*G t) :
    a ≤ u*tagMean hybridC 463181 z F + v*tagMean hybridC 463181 z G := by
  let P := oddPrimes z
  let ok := fun t : ℕ → ℝ => ∀ p ∈ P, Real.log p ≤ t p
  have aux (ps : List ℕ) (sub : ∀ p ∈ ps, p ∈ P) (t : ℕ → ℝ) (ht : ok t) :
      a ≤ u*averageTags hybridC 463181 F ps t + v*averageTags hybridC 463181 G ps t := by
    induction ps generalizing t with
    | nil => exact lower _ ht
    | cons p ps ih =>
      have hp : p ∈ P := sub p (by simp)
      have rest : ∀ p ∈ ps, p ∈ P := fun p h => sub p (List.mem_cons_of_mem _ h)
      have upd (s : ℝ) (hs : Real.log p ≤ s) : ok (Function.update t p s) := by
        intro q hq
        by_cases he : q = p
        · simpa [he] using hs
        · simpa [Function.update_of_ne he] using ht q hq
      by_cases h : (p : ℝ) < 463181
      · let draw := fun w : ℝ => (hybridC / oddEuler p) / (1-w/p)
        let f := fun w : ℝ => averageTags hybridC 463181 F ps (Function.update t p (draw w))
        let g := fun w : ℝ => averageTags hybridC 463181 G ps (Function.update t p (draw w))
        have ints (H : (ℕ → ℝ) → ℝ) (hh : BoundedTagFn H) :
            IntervalIntegrable (fun w => averageTags hybridC 463181 H ps
              (Function.update t p (draw w))) volume 0 1 := by
          obtain ⟨hm, b, hb⟩ := average_bounded hybridC 463181 hh ps
          apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0:ℝ) ≤ 1)).2
          apply Integrable.of_bound _ b (Filter.Eventually.of_forall fun _ => hb _)
          apply Measurable.aestronglyMeasurable
          apply hm.comp
          apply (measurable_update t (a := p)).comp
          dsimp [draw]
          fun_prop
        have hf' : IntervalIntegrable f volume 0 1 := ints F hf
        have hg' : IntervalIntegrable g volume 0 1 := ints G hg
        have major (w : ℝ) (hw : w ∈ Set.Icc 0 1) : a ≤ u*f w + v*g w := by
          apply ih rest _ (upd _ ?_)
          have hp2 := (mem_filter.mp hp).2
          have hpr : (2:ℝ) < p := by exact_mod_cast hp2.2
          have hB : p ∈ oddPrimes 463181 := mem_filter.mpr
            ⟨mem_range.mpr (Nat.lt_ceil.mpr h), hp2⟩
          have h0 := rosser.record.2 p hB
          have hc : 0 ≤ hybridC/oddEuler p :=
            (Real.log_nonneg (by linarith only [hpr])).trans h0
          have hw' : w/p < 1 := (div_lt_one (by linarith only [hpr])).mpr
            (by linarith only [hw.2, hpr])
          apply h0.trans
          apply (le_div_iff₀ (by linarith only [hw'] : 0 < 1-w/p)).mpr
          exact mul_le_of_le_one_right hc (sub_le_self _ (div_nonneg hw.1 (by linarith only [hpr])))
        have hI := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
          ((hf'.const_mul u).add (hg'.const_mul v)) major
        rw [intervalIntegral.integral_add (hf'.const_mul u) (hg'.const_mul v),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hI
        simpa [averageTags, h, f, g, draw] using hI
      · simpa [averageTags, h] using ih rest _ (upd _ le_rfl)
  apply aux
  · simpa [P]
  · intro p _
    rfl

/-- Exact average of the signed odd-tree term on the genuine quotient.
The effective mark cutoff is min(z,Y^(1/3)). -/
theorem outerCharge_oddTree (rosser : RosserAPI) (sq : SelbergAPI) (r : BandRow)
    (n q : ℕ) (lev cut : ℚ) (hn : 0 < n) (hq : 0 < q) (hk : (r.kernel n).Valid)
    (hzq : (r.kernel n).z ≤ q) (hδ : 0 ≤ (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2)
    (M : ℝ) (hM : 2 < M) (hcut : M ≤ (r.kernel n).cut q)
    (effective : M = min (r.cut n cut) (Real.exp (Real.log (r.cut n lev)/3))) :
    let k := r.kernel n
    let z := r.cut n cut
    let Y := r.cut n lev
    outerCharge r n q ≤ (k.W-k.w q) * (((1-(r.delta:ℝ))*(2*n)/(2*(q:ℝ))) *
        tagMean hybridC 463181 z (fun t => densityMain .upper (oddPrimes z) t Y)) +
      quotientTotal r n q (oddRemainingMarks k q M) +
      (OuterKernel.oddTree lev cut 463181).remainderAt r n q := by
  dsimp only
  rw [oddTree_remainder_eq sq _ _ _ _ _ _ hn hq hδ]
  let z := r.cut n cut
  let Y := r.cut n lev
  let k := r.kernel n
  let C := k.W - k.w q
  let A := ((1-(r.delta:ℝ))*(2*n)/(2*(q:ℝ)))
  let rest := quotientTotal r n q (oddRemainingMarks k q M)
  let F := fun t => densityMain .upper (oddPrimes z) t Y
  let G := oddTreeWindowError r n q z Y
  have hf : BoundedTagFn F := by
    simpa only [F, densityMain, div_eq_mul_inv] using
      coefficient_sum_bounded (oddPrimes z) Y (fun S => (∏ p ∈ S,(p:ℝ))⁻¹)
  have hg : BoundedTagFn G := coefficient_sum_bounded (oddPrimes z) Y _
  have raw := affine_average rosser z hf hg (outerCharge r n q - rest) (C*A) C (by
    intro t ht
    have first (p : ℕ) (hp : p ∈ oddPrimes z) (hMp : M ≤ p) : Real.log Y ≤ 3*t p := by
      have hpz : (p : ℝ) < z := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hp).1)
      rw [effective] at hMp
      have hlev := (min_le_iff.mp hMp).resolve_left hpz.not_ge
      have hlog := Real.log_le_log (Real.exp_pos _) hlev
      rw [Real.log_exp] at hlog
      change Real.log Y / 3 ≤ _ at hlog
      linarith only [hlog, ht p hp]
    have fix := outerCharge_fixedOddTree rosser r n q z Y M t hk hq hzq hM hcut first
    change outerCharge r n q ≤ C*(A*F t + G t) + rest at fix
    linarith only [fix])
  change outerCharge r n q ≤ C*(A*tagMean hybridC 463181 z F) + rest +
    C*tagMean hybridC 463181 z G
  linarith only [raw]

/-- Exact cutoff and geometric tests for a hybrid tree fine step. -/
def oddCellOK (r : BandRow) (s : AbelStep) (lev cut : ℚ) : Bool :=
  let e := min cut (lev/3)
  decide (0 < e ∧ 0 < r.tau ∧ 2 ≤ r.tau*r.lo*e ∧ r.a ≤ s.lo ∧
    e ≤ s.lo ∧ e+e+s.hi ≤ 1)

/-- The two charges the numerical certificate still has to pay at q. -/
def OddTariff (r : BandRow) (s : AbelStep) (lev cut : ℚ) : Prop :=
  OnRow r fun n => ∀ q ∈ LegendreInputs.primesLT (r.cut n s.hi), r.cut n s.lo ≤ (q : ℝ) →
    let k := r.kernel n
    let z := r.cut n cut
    let Y := r.cut n lev
    (k.W-k.w q) * (((1-(r.delta:ℝ))*(2*n)/(2*(q:ℝ))) *
        tagMean hybridC 463181 z (fun t => densityMain .upper (oddPrimes z) t Y)) +
      quotientTotal r n q (oddRemainingMarks k q (r.cut n (min cut (lev/3)))) ≤
        r.unitMass n * s.height / q

theorem oddCell_price (rosser : RosserAPI) (sq : SelbergAPI) (r : BandRow)
    (j : BlockJob) (s : AbelStep) (lev cut : ℚ) (model : j.model = .oddTree lev cut 463181)
    (ok : oddCellOK r s lev cut = true) (valid : OnRow r fun n => (r.kernel n).Valid)
    (hδ : 0 ≤ (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) (price : OddTariff r s lev cut) :
    PrimeHeightJob r j s := by
  let e := min cut (lev/3)
  obtain ⟨he, hτ, h2, ha, hleft, hsum⟩ := of_decide_eq_true ok
  intro n hn hc q hq hlo
  rw [model]
  let k := r.kernel n
  have hk := valid n hn hc
  have hd : 0 < k.D := zero_lt_one.trans hk.base
  have mono (u v : ℚ) (huv : u ≤ v) : r.cut n u ≤ r.cut n v :=
    Real.rpow_le_rpow_of_exponent_le hk.base.le (by exact_mod_cast huv)
  have ⟨hstop, hp⟩ := Nat.mem_primesBelow.mp hq
  have hhi : (q:ℝ) < r.cut n s.hi := Nat.lt_ceil.mp hstop
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hp.pos
  have hsize : r.cut n e ^ 2 * q ≤ k.D := by
    calc
      _ ≤ r.cut n e ^ 2 * r.cut n s.hi := mul_le_mul_of_nonneg_left hhi.le (sq_nonneg _)
      _ = k.D ^ ((e:ℝ)+e+s.hi) := by simp only [BandRow.cut, k, Real.rpow_add hd, pow_two]
      _ ≤ k.D ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hk.base.le (by exact_mod_cast hsum)
      _ = k.D := Real.rpow_one _
  have hcut : r.cut n e ≤ k.cut q := le_max_of_le_right (le_min ((mono _ _ hleft).trans hlo)
    (Real.le_sqrt_of_sq_le ((le_div_iff₀ hqr).mpr hsize)))
  have eval (u : ℚ) : r.cut n u = Real.exp ((r.tau:ℝ) * logX n * u) := by
    change Real.exp _ ^ (u:ℝ) = _
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  have hM : 2 < r.cut n e := by
    rw [eval]
    have hbound : (2:ℝ) ≤ (r.tau:ℝ)*(r.lo:ℝ)*(e:ℝ) := by exact_mod_cast h2
    have hl := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc.1 (by exact_mod_cast hτ.le : 0 ≤ (r.tau:ℝ)))
      (by exact_mod_cast he.le : 0 ≤ (e:ℝ))
    exact (by linarith only [Real.add_one_le_exp (2:ℝ)] : 2 < Real.exp 2).trans_le
      (Real.exp_le_exp.mpr (hbound.trans hl))
  have effective : r.cut n e = min (r.cut n cut) (Real.exp (Real.log (r.cut n lev)/3)) := by
    have third : r.cut n (lev/3) = Real.exp (Real.log (r.cut n lev)/3) := by
      rw [eval, eval, Real.log_exp]
      congr 1
      push_cast
      ring
    rw [← third]
    rcases le_total cut (lev/3) with h | h
    · simp only [e, min_eq_left h, min_eq_left (mono _ _ h)]
    · simp only [e, min_eq_right h, min_eq_right (mono _ _ h)]
  have bound := outerCharge_oddTree rosser sq r n q lev cut hn hp.pos hk
    ((mono _ _ ha).trans hlo) hδ _ hM hcut effective
  exact bound.trans (add_le_add (price n hn hc q hq hlo) le_rfl)

theorem oddMarks_zero (k : Skeleton.Greaves) (q b : ℕ) (M : ℝ) (hM : M ≤ k.z) :
    oddRemainingMarks k q M b = 0 := by
  have he : primeBand b k.z M = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hp
    exact (not_lt_of_ge (hM.trans hlo)) hhi
  simp only [oddRemainingMarks, he, sum_empty]

/-- Price the hybrid mean in OddTariff through the R23 main/loss comparison.
R4 still needs its concrete level-64 norm for the frozen pricing table. -/
theorem oddMeanDensity_le (h : LegendreInputs.PrimeEstimates) (rosser : RosserAPI)
    (z Y : ℝ) (hz : 463181 < z) (hs : 1 ≤ Real.log Y / Real.log z) :
    tagMean hybridC 463181 z (fun t => densityMain .upper (oddPrimes z) t Y) ≤
      oddEuler z * (1 + layerSum .upper (100027/100000) (Real.log Y / Real.log z)
        (oddPrimes z).card) := by
  let F := fun t => densityMain .upper (oddPrimes z) t Y
  let G := fun t => boundaryMass .upper (oddPrimes z) t Y
  have hrel (t : ℕ → ℝ) : F t = oddEuler z + G t := by
    simpa only [F, G, oddEuler, ite_true, one_mul] using
      rosser.failure .upper (oddPrimes z) t Y (fun p hp => (mem_filter.mp hp).2.1)
  have hF : BoundedTagFn F := by
    simpa only [F, densityMain, div_eq_mul_inv] using
      coefficient_sum_bounded (oddPrimes z) Y (fun S => (∏ p ∈ S,(p:ℝ))⁻¹)
  have hG : BoundedTagFn G := by
    have he : G = fun t => F t - oddEuler z := funext fun t => by linarith only [hrel t]
    rw [he]
    obtain ⟨hm, M, hb⟩ := hF
    exact ⟨hm.sub measurable_const, M + ‖oddEuler z‖, fun t =>
      (norm_sub_le _ _).trans (add_le_add (hb t) le_rfl)⟩
  have hmean := affine_average rosser z hF hG (-(oddEuler z)) (-1) 1
    (fun t _ => by linarith only [hrel t])
  have hc : 0 < hybridC := lt_of_lt_of_le (by norm_num) rosser.record.1
  have hb := rosser.averaged .upper hybridC 463181 z Y (100027/100000)
    hc (by norm_num) (by linarith only [hz]) (by norm_num) (fun _ => rfl)
    (by rw [min_eq_left hz.le]; exact rosser.record.2)
    (by rw [ite_eq_right hz.not_ge]; exact rosser.mixed h.dim _)
    (by simpa [tagTop, hz.not_ge] using hs)
  simp only [tagTop, ite_eq_right hz.not_ge] at hb
  change tagMean hybridC 463181 z G ≤ _ at hb
  change tagMean hybridC 463181 z F ≤ _
  linarith only [hmean, hb]

theorem oddMeanDensity_tail (h : LegendreInputs.PrimeEstimates) (rosser : RosserAPI)
    (z Y N : ℝ) (hz : 463181 < z) (hs : 1 ≤ Real.log Y / Real.log z) (hN : 0 ≤ N)
    (h64 : ∀ u : ℝ, 2 ≤ u → lossLayer (100027/100000) 64 u ≤ N * rosserH u) :
    let s := Real.log Y / Real.log z
    tagMean hybridC 463181 z (fun t => densityMain .upper (oddPrimes z) t Y) ≤
      oddEuler z * (1 + (layerSum .upper (100027/100000) s 64 +
        N * rosserH s * (0.99:ℝ)/(1-0.99^2))) := by
  have ev : 0 ≤ oddEuler z := by
    apply Finset.prod_nonneg
    intro p hp
    have hpos := (mem_filter.mp hp).2.2
    have hpr : (2:ℝ) < p := by exact_mod_cast hpos
    have pos : 0 < (p:ℝ) := by linarith
    exact sub_nonneg.mpr ((div_le_one₀ pos).mpr (by linarith))
  have bound := rosser.tail .upper (100027/100000) (Real.log Y / Real.log z) N
    (oddPrimes z).card (by norm_num) hs hN h64
  apply (oddMeanDensity_le h rosser z Y hz hs).trans
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl bound) ev

private def treeDomain (j : BlockJob) : Bool :=
  match j.block.method, j.model with
  | .fourierRosser, .oddTree lev cut B =>
    decide (B = 463181) && j.block.steps.all (fun s => oddCellOK tightRow s lev cut)
  | .fourierRosser, _ => false
  | _, _ => true

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem domains_checked : tightPlan.jobs.all treeDomain = true := by decide +kernel

theorem tightTreeDomain (j : BlockJob) (hj : j ∈ tightPlan.jobs)
    (hm : j.block.method = .fourierRosser) :
    ∃ lev cut, j.model = .oddTree lev cut 463181 ∧
      ∀ s ∈ j.block.steps, oddCellOK tightRow s lev cut = true := by
  have pass := List.all_eq_true.mp domains_checked j hj
  cases he : j.model with
  | pointwise => simp [treeDomain, hm, he] at pass
  | square rad cut share => simp [treeDomain, hm, he] at pass
  | oddTree lev cut B =>
    simp only [treeDomain, hm, he, Bool.and_eq_true, decide_eq_true_eq] at pass
    exact ⟨lev, cut, by rw [pass.1], List.all_eq_true.mp pass.2⟩

private def queryCheck (j : BlockJob) : Bool :=
  match j.model with
  | .oddTree lev cut _ => decide (0 < cut ∧ 261/20 ≤ tightRow.tau*tightRow.lo*cut ∧
      1 ≤ lev/cut ∧ lev/cut ≤ 16)
  | _ => true

set_option maxRecDepth 30000 in
private theorem query_checked : tightPlan.jobs.all queryCheck = true := by decide +kernel

/-- Each of the 28 actual queries is on the hybrid branch and has a fixed
ratio in the range of the 1/2048 table, uniformly in the window. -/
theorem tightTreeQuery (j : BlockJob) (hj : j ∈ tightPlan.jobs) (lev cut : ℚ)
    (model : j.model = .oddTree lev cut 463181) (n : ℕ) (hc : tightRow.Contains (logX n)) :
    463181 < tightRow.cut n cut ∧
      Real.log (tightRow.cut n lev) / Real.log (tightRow.cut n cut) = ((lev/cut : ℚ) : ℝ) ∧
      1 ≤ lev/cut ∧ lev/cut ≤ 16 := by
  have ok := List.all_eq_true.mp query_checked j hj
  simp only [queryCheck, model, decide_eq_true_eq] at ok
  obtain ⟨hcut, hmin, h1, h16⟩ := ok
  let ell := (tightRow.tau:ℝ) * logX n
  have posτ : (0:ℝ) < tightRow.tau := by exact_mod_cast (show 0 < tightRow.tau by decide +kernel)
  have hcut' : (0:ℝ) < cut := by exact_mod_cast hcut
  have hmin' := (Rat.cast_le (K := ℝ)).mpr hmin
  push_cast at hmin'
  have hℓ : 261/20 ≤ ell*cut := hmin'.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc.1 posτ.le) hcut'.le)
  have he : ell ≠ 0 := by intro hh; rw [hh, zero_mul] at hℓ; norm_num at hℓ
  have val (u : ℚ) : tightRow.cut n u = Real.exp (ell*u) := by
    change Real.exp ell ^ (u:ℝ) = _
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  refine ⟨?_, ?_, h1, h16⟩
  · rw [val]
    exact (by interval_cert 32 32 : (463181:ℝ) < Real.exp (261/20)).trans_le (Real.exp_le_exp.mpr hℓ)
  · rw [val, val, Real.log_exp, Real.log_exp, Rat.cast_div]
    field_simp [he, hcut'.ne']

private def noTreeMark (j : BlockJob) : Bool := match j.model with
  | .oddTree l c _ => decide (min c (l/3) ≤ tightRow.a)
  | _ => false

set_option maxRecDepth 10000 in
private theorem zeroBlocksChecked :
    noTreeMark tightPlan.jobs[119] = true ∧ noTreeMark tightPlan.jobs[120] = true ∧
    noTreeMark tightPlan.jobs[121] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem tightTreeMarks_zero (i : Fin tightPlan.jobs.length) (hi : 119 ≤ i.val ∧ i.val ≤ 121)
    (lev cut : ℚ) (model : tightPlan.jobs[i].model = .oddTree lev cut 463181)
    (n q b : ℕ) (hd : 1 ≤ (tightRow.kernel n).D) :
    oddRemainingMarks (tightRow.kernel n) q (tightRow.cut n (min cut (lev/3))) b = 0 := by
  have good : noTreeMark tightPlan.jobs[i] = true := by
    have alts : i.val = 119 ∨ i.val = 120 ∨ i.val = 121 := by omega
    rcases alts with h | h | h
    all_goals
      revert h
      cases i with
      | mk k hk =>
        intro h
        change k = _ at h
        subst k
        first
        | exact zeroBlocksChecked.1
        | exact zeroBlocksChecked.2.1
        | exact zeroBlocksChecked.2.2
  rw [noTreeMark, model, decide_eq_true_eq] at good
  apply oddMarks_zero
  exact Real.rpow_le_rpow_of_exponent_le hd (by exact_mod_cast good)

#print axioms markCharge_le_cut
#print axioms sift_le_oddTree
#print axioms quotientOddTree_eq
#print axioms outerCharge_fixedOddTree
#print axioms outerCharge_oddTree
#print axioms oddCell_price
#print axioms oddMarks_zero
#print axioms oddMeanDensity_le
#print axioms oddMeanDensity_tail
#print axioms tightTreeDomain
#print axioms tightTreeQuery
#print axioms tightTreeMarks_zero

end
end LegendreP2.Proofs.G28
