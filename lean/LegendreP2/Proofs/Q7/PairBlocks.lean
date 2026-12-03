import LegendreP2.Proofs.Q7.PairSound

/-! Q7 · soundness of the pair-fee checker, part 2: the block theorems.

* `pairCharge_le` (generic): if `B.check r hiL`, then for every window `n` of the row, every exterior
  prime `q ∈ [D^t, D^{t1})`, every set `P` of primes in `[D^a, D^cut)` and every nonnegative
  coefficient bounded on each mesh cell by `cellCoef`,
     `Σ_{p∈P} c(p) · quotientTotal r n (q p) (sift · q) ≤ unitMass · claim / q`.
* `squarePairs_le`: the unpaid marks of a primary square, `quotientTotal r n q (remainingMarks k q S)`
  with `S = gramSupport (D^rad) (D^cut)` (G28 `SquareTariff`'s second term).
* `oddPairs_le`: the odd-tree unpaid marks `quotientTotal r n q (oddMarks k q (D^cut))`;
  `oddMarks` is G28 `oddRemainingMarks` restated verbatim (definitionally equal).
* `squareTariff_of_pairs`: G28 `SquareTariff` of a step from its main part and the block charge. -/

namespace LegendreP2.Proofs.Q7
open LegendreP2.Skeleton LegendreP2.Interval Finset
open LegendreP2.Proofs.G28 (quotientTotal remainingMarks pairPrimes pairWeight)
noncomputable section

/-- G28 `oddRemainingMarks`, restated verbatim. -/
def oddMarks (k : Greaves) (q : ℕ) (M : ℝ) (b : ℕ) : ℝ :=
  ∑ p ∈ primeBand b k.z M, k.w p * siftIndicator (b / p) q

def oddPairPrimes (k : Greaves) (M : ℝ) : Finset ℕ :=
  (range ⌈M⌉₊).filter fun p => p.Prime ∧ k.z ≤ p ∧ (p:ℝ) < M

theorem oddMarks_eq_pairs (r : BandRow) (n q : ℕ) (M : ℝ) (hq : 0 < q) :
    let k := r.kernel n
    quotientTotal r n q (oddMarks k q M) =
      ∑ p ∈ oddPairPrimes k M, k.w p * quotientTotal r n (q*p) (fun b => siftIndicator b q) := by
  classical
  let k := r.kernel n
  let P := oddPairPrimes k M
  have per (b : ℕ) (hb : b ≠ 0) : oddMarks k q M b =
      ∑ p ∈ P, k.w p * (if p ∣ b then siftIndicator (b/p) q else 0) := by
    have eq : primeBand b k.z M = P.filter (· ∣ b) := by
      ext p
      simp only [primeBand, P, oddPairPrimes, mem_filter, Nat.mem_primeFactors, hb, and_true,
        mem_range, Nat.lt_ceil]
      tauto
    unfold oddMarks
    rw [eq, sum_filter]
    apply sum_congr rfl
    intro p _
    split <;> simp
  have term (m : ℕ) (hm : m ∈ squareWindow n) :
      (if q ∣ m then oddMarks k q M (m/q) else 0) =
        ∑ p ∈ P, k.w p*(if q*p ∣ m then siftIndicator (m/(q*p)) q else 0) := by
    by_cases hd : q ∣ m
    · have hmpos := (Nat.zero_le _).trans_lt (mem_Ioo.mp hm).1
      rw [if_pos hd, per _ (Nat.div_pos (Nat.le_of_dvd hmpos hd) hq).ne']
      simp only [← Nat.dvd_div_iff_mul_dvd hd, Nat.div_div_eq_div_mul]
    · rw [if_neg hd, eq_comm]
      apply sum_eq_zero
      intro p _
      rw [if_neg (fun h => hd (dvd_trans (dvd_mul_right q p) h)), mul_zero]
  dsimp only
  unfold quotientTotal weightedTotal
  change (∑ m ∈ squareWindow n, _ * (if q ∣ m then oddMarks k q M (m/q) else 0)) =
    ∑ p ∈ P, k.w p*_
  calc
    _ = ∑ m ∈ squareWindow n, windowWeight n r.delta m *
        ∑ p ∈ P, k.w p*(if q*p ∣ m then siftIndicator (m/(q*p)) q else 0) :=
      sum_congr rfl fun m hm => congrArg (_ * ·) (term m hm)
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro p hp
      apply sum_congr rfl; intros
      ring

/-! ### Facts carried by a passing check -/

theorem stepsFit_bounds {a b : ℚ} {xs : List AbelStep} (h : stepsFit a xs b = true)
    {s : AbelStep} (hs : s ∈ xs) : a ≤ s.lo ∧ s.hi ≤ b := by
  induction xs generalizing a with
  | nil => simp at hs
  | cons t ts ih =>
    have hb := stepsFit_le h
    simp only [stepsFit, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, _, hab, _, _⟩, hft⟩ := h
    rcases List.mem_cons.mp hs with rfl | h
    · exact ⟨le_rfl, stepsFit_le hft⟩
    · have := ih hft h; exact ⟨hab.le.trans this.1, this.2⟩

structure CheckFacts (r : BandRow) (hiL : ℚ) (B : PairBlock) : Prop where
  hi : r.hi = some hiL
  a : 0 < r.a
  tau : 0 < r.tau
  lo : 0 < r.lo
  seven : 7 ≤ r.lo*r.tau*B.cut
  delta : 0 < r.delta ∧ r.delta ≤ 1/2
  U : 1/3 ≤ r.U
  curve : 0 ≤ r.curve
  VU : r.V ≤ r.a ∧ r.V ≤ r.U
  pq : B.pq.ok r hiL = true
  kind : B.kind.ok r hiL B.cut = true
  fit : stepsFit r.a (B.steps r hiL) B.cut = true
  knots : (B.steps r hiL).all (knotStep r) = true
  cells : (B.cells r).all (cellOK r hiL B) = true
  claim : B.charge r hiL ≤ B.claim

theorem PairBlock.facts {r : BandRow} {hiL : ℚ} {B : PairBlock} (h : B.check r hiL = true) :
    CheckFacts r hiL B := by
  unfold PairBlock.check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hi, a, tau, lo, seven, d0, d1, U, curve, VA, VU⟩, pq⟩, kind⟩, fit⟩, knots⟩, cells⟩,
    claim⟩ := h
  exact ⟨hi, a, tau, lo, seven, ⟨d0, d1⟩, U, curve, ⟨VA, VU⟩, pq, kind, fit, knots, cells, claim⟩

theorem RowFacts.of_check {r : BandRow} {hiL : ℚ} {B : PairBlock} (h : CheckFacts r hiL B)
    {n : ℕ} (hn : 1 ≤ n) (hc : r.Contains (logX n)) : RowFacts r hiL n :=
  ⟨hn, h.tau, h.lo, h.hi, h.delta, hc⟩

theorem cells_bounds {r : BandRow} {hiL : ℚ} {B : PairBlock} (h : CheckFacts r hiL B)
    {uv : ℚ × ℚ} (huv : uv ∈ B.cells r) : r.a ≤ uv.1 ∧ uv.2 ≤ B.cut ∧ 0 < uv.1 ∧ uv.1 < uv.2 := by
  have hs : mkStep r hiL B uv ∈ B.steps r hiL := List.mem_map_of_mem huv
  have b := stepsFit_bounds h.fit hs
  have m := stepsFit_mem h.fit hs
  exact ⟨b.1, b.2, m.1, m.2⟩

theorem unitMass_eq (r : BandRow) (n : ℕ) :
    r.unitMass n = (1-(r.delta:ℝ))*(2*n)/((r.tau:ℝ)*logX n) := rfl

/-- **Generic block bound.** -/
theorem pairCharge_le (pe : LegendreInputs.PrimeEstimates) {r : BandRow} {hiL : ℚ}
    {B : PairBlock} (hck : B.check r hiL = true) {n : ℕ} (hn : 1 ≤ n) (hc : r.Contains (logX n))
    (q : ℕ) (hq : q.Prime) (hqt : r.cut n B.pq.t ≤ q) (hqt1 : (q:ℝ) < r.cut n B.pq.t1)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ r.cut n r.a ≤ (p:ℝ) ∧ (p:ℝ) < r.cut n B.cut)
    (c : ℕ → ℝ) (hc0 : ∀ p, 0 ≤ c p)
    (hcoef : ∀ uv ∈ B.cells r, ∀ p : ℕ, p.Prime → r.cut n uv.1 ≤ (p:ℝ) → (p:ℝ) < r.cut n uv.2 →
      c p ≤ cellCoef r hiL B.pq.t1 B.kind uv.1 uv.2) :
    ∑ p ∈ P, c p * quotientTotal r n (q*p) (fun b => siftIndicator b q) ≤
      r.unitMass n * B.claim / q := by
  have F := PairBlock.facts hck
  have hr := RowFacts.of_check F hn hc
  set ℓ : ℝ := (r.tau:ℝ) * logX n with hℓ
  have hℓ0 : 0 < ℓ := hr.ell_pos
  have hq' : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hδ1 : (0:ℝ) < 1 - r.delta := by
    have h := (Rat.cast_le (K := ℝ)).mpr F.delta.2
    push_cast at h; linarith
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set um := r.unitMass n with hum
  have hum0 : 0 < um := by rw [hum, unitMass_eq]; positivity
  let f : ℕ → ℝ := fun p => c p * quotientTotal r n (q*p) (fun b => siftIndicator b q) * (q/um)
  have hf0 : ∀ p, 0 ≤ f p := fun p =>
    mul_nonneg (mul_nonneg (hc0 p) (quotientTotal_nonneg r n (q*p) q)) (by positivity)
  have hf : ∀ s ∈ B.steps r hiL, ∀ p : ℕ, p.Prime → r.cut n s.lo ≤ (p:ℝ) →
      (p:ℝ) < r.cut n s.hi → f p ≤ s.height / p := by
    intro s hs p pp hlo hhi
    obtain ⟨uv, huv, rfl⟩ := List.mem_map.mp hs
    have hp' : (0:ℝ) < p := by exact_mod_cast pp.pos
    have hcp := hcoef uv huv p pp hlo hhi
    have ok := List.all_eq_true.mp F.cells uv huv
    simp only [cellOK, Bool.or_eq_true, decide_eq_true_eq] at ok
    change f p ≤ (cellHeight r hiL B uv.1 uv.2 : ℝ) / p
    unfold cellHeight
    by_cases h0 : cellCoef r hiL B.pq.t1 B.kind uv.1 uv.2 = 0
    · rw [if_pos h0]
      have : c p = 0 := le_antisymm (by have := hcp; rw [h0] at this; exact_mod_cast this) (hc0 p)
      simp [f, this]
    · rw [if_neg h0]
      have hpr := ok.resolve_left h0
      set coef := cellCoef r hiL B.pq.t1 B.kind uv.1 uv.2
      set price := cellPrice r hiL B.pq uv.2
      have hcoef0 : (0:ℝ) ≤ coef := (hc0 p).trans hcp
      have sv := cell_sieve pe hr F.pq uv.2 hpr q p hq.pos pp.pos hqt hqt1 hhi
      have hH : ((coef * price : ℚ) : ℝ) ≤ (rndUp (coef*price) : ℚ) := by exact_mod_cast le_rndUp _
      push_cast at hH
      have hQT0 := quotientTotal_nonneg r n (q*p) q
      have key : f p ≤ (coef:ℝ) * (((1-(r.delta:ℝ))*(2*n)/((q*p:ℕ):ℝ)) * ((price:ℝ)/ℓ)) * (q/um) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hcp sv hQT0 hcoef0) (by positivity)
      have e : (coef:ℝ) * (((1-(r.delta:ℝ))*(2*n)/((q*p:ℕ):ℝ)) * ((price:ℝ)/ℓ)) * (q/um) =
          (coef:ℝ) * price / p := by
        rw [hum, unitMass_eq]
        push_cast
        rw [← hℓ]
        field_simp
      rw [e] at key
      exact key.trans (div_le_div_of_nonneg_right hH hp'.le)
  have abel := pairAbel pe r n hc F.tau.le hr.base (B.steps r hiL) r.a B.cut F.a F.fit F.knots
    F.seven f hf0 hf P hP
  have hcl : (B.charge r hiL : ℝ) ≤ B.claim := by exact_mod_cast F.claim
  have sum_eq : ∑ p ∈ P, c p * quotientTotal r n (q*p) (fun b => siftIndicator b q) =
      (um/q) * ∑ p ∈ P, f p := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    simp only [f]
    field_simp
  rw [sum_eq]
  calc (um/q) * ∑ p ∈ P, f p ≤ (um/q) * B.claim := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold PairBlock.charge at hcl
        exact abel.trans hcl
    _ = um * B.claim / q := by ring

theorem wq_nonneg {r : BandRow} (hU : 1/3 ≤ r.U) (hcurve : 0 ≤ r.curve) (hVU : r.V ≤ r.U)
    {x : ℚ} (hx : r.V ≤ x) : 0 ≤ wq r x := by
  unfold wq
  apply le_min (by linarith) (le_min (by linarith) _)
  have : 0 ≤ r.U - 1/3 := by linarith
  positivity

theorem gram_mem_lt {R C : ℝ} {p : ℕ} (hp : p.Prime) (h : p ∈ gramSupport R C) : (p:ℝ) < C := by
  have := (mem_filter.mp h).2.2.2 p (hp.mem_primeFactors dvd_rfl hp.ne_zero)
  exact this

/-- Coefficient of one cell of a square block: the unpaid mark of `p ∈ [D^u, D^v)` at
`q < D^{t1}` is at most `cellCoef`. -/
theorem square_coef_le {r : BandRow} {hiL : ℚ} {B : PairBlock} (F : CheckFacts r hiL B)
    (rad g d I : ℚ) (hkind : B.kind = .square rad g d I) {n : ℕ} (hr : RowFacts r hiL n)
    (S : Finset ℕ) (hSdef : S = gramSupport (r.cut n rad) (r.cut n B.cut))
    (hGl : (g:ℝ)*((r.tau:ℝ)*logX n) + d ≤ gram S)
    (q : ℕ) (hq : q.Prime) (hqt1 : (q:ℝ) < r.cut n B.pq.t1)
    (u v : ℚ) (ha : r.a ≤ u) (hvc : v ≤ B.cut) (hu0 : 0 < u) (huv : u < v)
    (p : ℕ) (pp : p.Prime) (hlo : r.cut n u ≤ (p:ℝ)) (hhi : (p:ℝ) < r.cut n v) :
    pairWeight (r.kernel n) q S p ≤ (cellCoef r hiL B.pq.t1 B.kind u v : ℝ) := by
  set ℓ : ℝ := (r.tau:ℝ) * logX n with hℓ
  have hℓ0 : 0 < ℓ := hr.ell_pos
  have kok := F.kind
  rw [hkind] at kok
  simp only [PairKind.ok, decide_eq_true_eq] at kok
  obtain ⟨hcr, hg1, hg2, hy1, hyI⟩ := kok
  rw [hkind]
  simp only [cellCoef, pairWeight]
  set W := worstRatio r hiL rad g d u with hW
  set lam := max 0 (1 - I*W) with hlamdef
  set K' := (r.U - r.V) - wq r B.pq.t1 with hK'
  have hp1 : 1 ≤ p := pp.one_lt.le
  have hv0 : (0:ℚ) ≤ v := (hu0.trans huv).le
  have wp := weight_le r n p F.U F.curve hr.base hp1 v hv0 hhi
  have t1pos : (0:ℚ) ≤ B.pq.t1 := by
    obtain ⟨⟨ht0, htt1, _⟩, _⟩ := PQData.ok_facts F.pq
    linarith
  have wqq := weight_le r n q F.U F.curve hr.base hq.one_lt.le B.pq.t1 t1pos hqt1
  have hK : (K':ℝ) ≤ (r.kernel n).W - (r.kernel n).w q := by
    change ((r.U - r.V - wq r B.pq.t1 : ℚ):ℝ) ≤ ((r.U:ℚ):ℝ) - r.V - _
    push_cast; linarith
  have hK0 : (0:ℝ) ≤ K' := by
    have : 0 ≤ K' := by
      simp only [hK', wq]
      linarith [min_le_left (r.U - r.V) (min (B.pq.t1 - r.V) (r.curve * 9 * (r.U - 1/3) * B.pq.t1^2))]
    exact_mod_cast this
  have hpR : (p:ℝ) ≤ r.cut n rad :=
    (hhi.le.trans (cut_mono r n hr.base hvc)).trans (cut_mono r n hr.base hcr)
  have hR1 : 1 < r.cut n rad := (by exact_mod_cast pp.one_lt : (1:ℝ) < p).trans_le hpR
  have hpa : r.cut n r.a ≤ (p:ℝ) := (cut_mono r n hr.base ha).trans hlo
  have hy : ((expPoint 16 (r.a*ellLo r)).lo : ℝ) ≤ p := by
    have e := Q5.RestrictedCheck.exp_lo 16 (r.a*ellLo r)
    have e2 : Real.exp (((r.a*ellLo r : ℚ):ℝ)) ≤ r.cut n r.a := by
      rw [cut_eq]; apply Real.exp_le_exp.mpr; push_cast
      exact mul_le_mul_of_nonneg_left hr.ell_lo (by exact_mod_cast F.a.le)
    exact e.trans (e2.trans hpa)
  have hy1' : (1:ℝ) < (expPoint 16 (r.a*ellLo r)).lo := by exact_mod_cast hy1
  have hyI' : ((expPoint 16 (r.a*ellLo r)).lo : ℝ) ≤
      I*(((expPoint 16 (r.a*ellLo r)).lo : ℝ) - 1) := by exact_mod_cast hyI
  have hp1r : (1:ℝ) < p := by exact_mod_cast pp.one_lt
  have hinfl : (p:ℝ)/((p:ℝ)-1) ≤ I := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hI0 : (0:ℝ) ≤ I := by
    have : (0:ℝ) ≤ (p:ℝ)/((p:ℝ)-1) := div_nonneg (by positivity) (by linarith)
    linarith
  have hGl0 : 0 < (g:ℝ)*ℓ + d := by
    have a0 : (0:ℝ) < g*((ellLo r:ℚ):ℝ) + d := by exact_mod_cast hg1
    have a1 : (0:ℝ) < g*((r.tau*hiL:ℚ):ℝ) + d := by exact_mod_cast hg2
    rcases le_total 0 (g:ℝ) with hg | hg
    · nlinarith [mul_le_mul_of_nonneg_left hr.ell_lo hg]
    · nlinarith [mul_le_mul_of_nonpos_left hr.ell_hi hg]
  have hLp : Real.log (r.cut n rad) - Real.log p ≤ ((rad:ℝ) - u)*ℓ := by
    have e1 : Real.log (r.cut n rad) = rad*ℓ := by rw [cut_eq, Real.log_exp]
    have e2 : (u:ℝ)*ℓ ≤ Real.log p := by
      have := Real.log_le_log (by rw [cut_eq]; positivity) hlo
      rw [cut_eq, Real.log_exp] at this; exact this
    rw [e1]; linarith
  have ca := coeff_abs_le (r.cut n rad) (r.cut n B.cut) p pp hR1 hpR I hinfl _ hGl0
    (hSdef ▸ hGl) _ hLp
  rw [← hSdef] at ca
  have hmob := frac_le_max (α := ((rad:ℝ) - u)) (β := 1.48) (γ := (g:ℝ)) (δ := (d:ℝ))
    hr.ell_lo hr.ell_hi (by exact_mod_cast hg1) (by exact_mod_cast hg2)
  have hWc : max ((((rad:ℝ) - u)*((ellLo r:ℚ):ℝ) + 1.48)/((g:ℝ)*((ellLo r:ℚ):ℝ) + d))
      ((((rad:ℝ) - u)*((r.tau*hiL:ℚ):ℝ) + 1.48)/((g:ℝ)*((r.tau*hiL:ℚ):ℝ) + d)) = (W:ℝ) := by
    rw [hW]; unfold worstRatio; push_cast; norm_num
  rw [hWc] at hmob
  have habs : |selbergCoeff S p| ≤ I * W := by
    refine ca.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hmob hI0
  have hone : 1 - (I:ℝ)*W ≤ 1 + selbergCoeff S p := by
    have := neg_abs_le (selbergCoeff S p); linarith
  have hsq : (lam:ℝ)^2 ≤ (1 + selbergCoeff S p)^2 := by
    rcases le_total (1 - I*W) 0 with h | h
    · have : lam = 0 := by rw [hlamdef]; exact max_eq_left h
      rw [this]; push_cast; rw [zero_pow two_ne_zero]; exact sq_nonneg _
    · have : lam = 1 - I*W := by rw [hlamdef]; exact max_eq_right h
      have h' : (0:ℝ) ≤ 1 - I*W := by exact_mod_cast h
      rw [this]; push_cast
      exact pow_le_pow_left₀ h' hone 2
  have hprod : (K':ℝ) * lam^2 ≤ ((r.kernel n).W - (r.kernel n).w q) * (1 + selbergCoeff S p)^2 :=
    mul_le_mul hK hsq (sq_nonneg _) (hK0.trans hK)
  push_cast
  exact max_le_max le_rfl (by linarith)

/-- **Square blocks**: the unpaid marks of the primary square at `q`. -/
theorem squarePairs_le (pe : LegendreInputs.PrimeEstimates) {r : BandRow} {hiL : ℚ}
    {B : PairBlock} (hck : B.check r hiL = true) (rad g d I : ℚ)
    (hkind : B.kind = .square rad g d I)
    (hGram : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
      (g:ℝ)*ℓ + d ≤ gram (gramSupport (Real.exp (rad*ℓ)) (Real.exp (B.cut*ℓ))))
    {n : ℕ} (hn : 1 ≤ n) (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (q : ℕ) (hq : q.Prime) (hqt : r.cut n B.pq.t ≤ q) (hqt1 : (q:ℝ) < r.cut n B.pq.t1) :
    quotientTotal r n q (remainingMarks (r.kernel n) q
      (gramSupport (r.cut n rad) (r.cut n B.cut))) ≤ r.unitMass n * B.claim / q := by
  have F := PairBlock.facts hck
  have hr := RowFacts.of_check F hn hc
  set S := gramSupport (r.cut n rad) (r.cut n B.cut) with hS
  rw [G28.remainingMarks_eq_pairs r n q S hk hq.pos]
  have hGl : (g:ℝ)*((r.tau:ℝ)*logX n) + d ≤ gram S := by
    have := hGram ((r.tau:ℝ)*logX n) hr.ell_lo
    rw [hS, cut_eq, cut_eq]
    exact this
  refine pairCharge_le pe hck hn hc q hq hqt hqt1 (pairPrimes (r.kernel n) q S) ?_
    (pairWeight (r.kernel n) q S) (fun p => le_max_left _ _) ?_
  · intro p hp
    obtain ⟨hpS, pp, hz, _⟩ := mem_filter.mp hp
    exact ⟨pp, hz, gram_mem_lt pp hpS⟩
  · intro uv huv p pp hlo hhi
    obtain ⟨ha, hvc, hu0, huv'⟩ := cells_bounds F huv
    exact square_coef_le F rad g d I hkind hr S hS hGl q hq hqt1 uv.1 uv.2 ha hvc hu0 huv' p pp hlo hhi

/-- **Odd-tree blocks**: the unpaid marks (full weight) below the effective cut `D^cut`. -/
theorem oddPairs_le (pe : LegendreInputs.PrimeEstimates) {r : BandRow} {hiL : ℚ}
    {B : PairBlock} (hck : B.check r hiL = true) (hkind : B.kind = .odd)
    {n : ℕ} (hn : 1 ≤ n) (hc : r.Contains (logX n))
    (q : ℕ) (hq : q.Prime) (hqt : r.cut n B.pq.t ≤ q) (hqt1 : (q:ℝ) < r.cut n B.pq.t1) :
    quotientTotal r n q (oddMarks (r.kernel n) q (r.cut n B.cut)) ≤ r.unitMass n * B.claim / q := by
  have F := PairBlock.facts hck
  have hr := RowFacts.of_check F hn hc
  rw [oddMarks_eq_pairs r n q _ hq.pos]
  have step : ∑ p ∈ oddPairPrimes (r.kernel n) (r.cut n B.cut),
      (r.kernel n).w p * quotientTotal r n (q*p) (fun b => siftIndicator b q) ≤
      ∑ p ∈ oddPairPrimes (r.kernel n) (r.cut n B.cut),
      max 0 ((r.kernel n).w p) * quotientTotal r n (q*p) (fun b => siftIndicator b q) :=
    sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (le_max_right _ _) (quotientTotal_nonneg _ _ _ _)
  refine step.trans ?_
  refine pairCharge_le pe hck hn hc q hq hqt hqt1 (oddPairPrimes (r.kernel n) (r.cut n B.cut)) ?_
    (fun p => max 0 ((r.kernel n).w p)) (fun p => le_max_left _ _) ?_
  · intro p hp
    obtain ⟨_, pp, hz, hM⟩ := mem_filter.mp hp
    exact ⟨pp, hz, hM⟩
  · intro uv huv p pp hlo hhi
    obtain ⟨ha, hvc, hu0, huv'⟩ := cells_bounds F huv
    rw [hkind]
    simp only [cellCoef]
    have hv0 : (0:ℚ) ≤ uv.2 := (hu0.trans huv').le
    have wp := weight_le r n p F.U F.curve hr.base pp.one_lt.le uv.2 hv0 hhi
    have w0 : (0:ℝ) ≤ wq r uv.2 := by
      have := wq_nonneg F.U F.curve F.VU.2 (show r.V ≤ uv.2 by linarith [F.VU.1])
      exact_mod_cast this
    exact max_le w0 wp

/-- **Glue to G28 `SquareTariff`**: a fine step of a square block is paid once its main Gram part
is paid with height `hm` and `hm + claim ≤ height`. -/
theorem squareTariff_of_pairs (pe : LegendreInputs.PrimeEstimates) {r : BandRow} {hiL : ℚ}
    {B : PairBlock} (hck : B.check r hiL = true) (rad g d I : ℚ)
    (hkind : B.kind = .square rad g d I)
    (hGram : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
      (g:ℝ)*ℓ + d ≤ gram (gramSupport (Real.exp (rad*ℓ)) (Real.exp (B.cut*ℓ))))
    (valid : OnRow r fun n => (r.kernel n).Valid) (s : AbelStep) (hm : ℚ)
    (hsub : B.pq.t ≤ s.lo ∧ s.hi ≤ B.pq.t1)
    (hmain : OnRow r fun n => ∀ q ∈ LegendreInputs.primesLT (r.cut n s.hi), r.cut n s.lo ≤ (q:ℝ) →
      ((r.kernel n).W - (r.kernel n).w q) * (((1-(r.delta:ℝ))*(2*n)/q) *
        (1/gram (gramSupport (r.cut n rad) (r.cut n B.cut)))) ≤ r.unitMass n * hm / q)
    (hsum : hm + B.claim ≤ s.height) : G28.SquareTariff r s rad B.cut := by
  intro n hn hc q hq hlo
  have F := PairBlock.facts hck
  have hr := RowFacts.of_check F hn hc
  obtain ⟨hstop, pp⟩ := Nat.mem_primesBelow.mp hq
  have hqhi : (q:ℝ) < r.cut n s.hi := Nat.lt_ceil.mp hstop
  have hqt : r.cut n B.pq.t ≤ q := (cut_mono r n hr.base hsub.1).trans hlo
  have hqt1 : (q:ℝ) < r.cut n B.pq.t1 := hqhi.trans_le (cut_mono r n hr.base hsub.2)
  have pair := squarePairs_le pe hck rad g d I hkind hGram hn hc (valid n hn hc) q pp hqt hqt1
  have main := hmain n hn hc q hq hlo
  have hq' : (0:ℝ) < q := by exact_mod_cast pp.pos
  have hum : 0 ≤ r.unitMass n := by
    rw [unitMass_eq]
    have hδ : (r.delta:ℝ) ≤ 1/2 := by
      have h := (Rat.cast_le (K := ℝ)).mpr F.delta.2; push_cast at h; exact h
    have : (0:ℝ) ≤ 1 - r.delta := by linarith
    exact div_nonneg (by positivity) hr.ell_pos.le
  have hs : ((hm + B.claim : ℚ) : ℝ) ≤ s.height := by exact_mod_cast hsum
  push_cast at hs
  dsimp only
  calc _ ≤ r.unitMass n * hm / q + r.unitMass n * B.claim / q := add_le_add main pair
    _ = r.unitMass n * (hm + B.claim) / q := by ring
    _ ≤ r.unitMass n * s.height / q := by
      apply div_le_div_of_nonneg_right _ hq'.le
      exact mul_le_mul_of_nonneg_left hs hum

/-- Rounding a Gram floor `g·ℓ + d` down (data hygiene for the generated blocks). -/
theorem gram_round_le {g d g' d' : ℚ} {ℓ G : ℝ} (h : (g:ℝ)*ℓ + (d:ℝ) ≤ G) (eg : g' ≤ g)
    (ed : d' ≤ d) (hl : (0:ℝ) ≤ ℓ) : (g':ℝ)*ℓ + (d':ℝ) ≤ G := by
  have e1 : (g':ℝ) ≤ g := by exact_mod_cast eg
  have e2 : (d':ℝ) ≤ d := by exact_mod_cast ed
  nlinarith

end
end LegendreP2.Proofs.Q7
