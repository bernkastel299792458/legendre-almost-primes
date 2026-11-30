import LegendreP2.Primes.EndpointGrid

/-! F8/P3, L0b §2A. The suffix maximum used by S8/S9 small_endpoints:
both sides of every prime jump before 60001 are tested relative to that
reference value. The same fee covers the entire unbounded ray. -/
namespace LegendreP2.Primes

open Finset Real

noncomputable def referenceCenter : ℝ := Hleft 60001 - log (log 60001)

noncomputable def centeredJumpCost (p : ℕ) : ℝ :=
  max |Hleft p - log (log p) - referenceCenter| |primeH p - log (log p) - referenceCenter|

/-- The second value sampled at a prime adds exactly its reciprocal. -/
theorem primeH_eq_Hleft_add {p : ℕ} (hp : p.Prime) : primeH p = Hleft p + (p:ℝ)⁻¹ := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have h := strict_on_cell (k := n) (x := ((n+1:ℕ):ℝ)) (by push_cast; linarith)
    (by push_cast; rfl)
  rw [h]
  linarith only [prime_jump hp]

private noncomputable def jumpCosts (p : ℕ) : Finset ℝ := by
  classical
  exact insert 0 (((primesLT 60001).filter (p ≤ ·)).image centeredJumpCost)

/-- Analytic reference fee plus the maximum centered deviation, reading
the jump at p itself and every subsequent jump strictly before 60001. -/
noncomputable def smallEndpointSuffix (p : ℕ) : ℝ :=
  1 / (11:ℝ)^3 + (jumpCosts p).max' (by
    classical
    exact insert_nonempty ..)

private lemma loglog_mono {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    log (log x) ≤ log (log y) :=
  log_le_log (log_pos hx) (log_le_log (zero_lt_one.trans hx) hxy)

/-- Jump comparisons imply the centered envelope throughout the finite range.
The upper comparison uses the last prime at or below x. The lower comparison
uses the first prime at or above x, or the reference point beyond the last jump. -/
theorem centeredEnvelope_of_jumps {p : ℕ} (hp : p.Prime) {e : ℝ} (he : 0 ≤ e)
    (hj : ∀ q : ℕ, p ≤ q → (q:ℝ) < 60001 → q.Prime → centeredJumpCost q ≤ e)
    {x : ℝ} (hx : (p:ℝ) ≤ x) (hr : x < 60001) :
    |Hleft x - log (log x) - referenceCenter| ≤ e := by
  classical
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hx1 := hp1.trans_le hx
  have hx0 := zero_lt_one.trans hx1
  let A := primesLE ⌊x⌋₊
  have hpA : p ∈ A := (mem_primesLE_real hx0.le).mpr ⟨hx,hp⟩
  let q := A.max' ⟨p,hpA⟩
  have hqA : q ∈ A := A.max'_mem _
  obtain ⟨hqx,hqp⟩ := (mem_primesLE_real hx0.le).mp hqA
  have hq1 : (1:ℝ) < q := by exact_mod_cast hqp.one_lt
  have hq := hj q (A.le_max' _ hpA) (hqx.trans_lt hr) hqp
  have hU : Hleft x ≤ primeH q := by
    unfold Hleft primeH
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
    intro r hrx
    obtain ⟨hr',hpr⟩ := (mem_primesLT_real hx0.le).mp hrx
    apply (mem_primesLE_real (Nat.cast_nonneg (α:=ℝ) q)).mpr
    refine ⟨?_,hpr⟩
    have hrA : r ∈ A := (mem_primesLE_real hx0.le).mpr ⟨hr'.le,hpr⟩
    exact_mod_cast A.le_max' r hrA
  apply abs_le.mpr
  constructor
  · let B := (primesLT 60001).filter fun r : ℕ ↦ x ≤ (r:ℝ)
    by_cases hb : B.Nonempty
    · let r := B.min' hb
      obtain ⟨hrf,hxr⟩ := mem_filter.mp (show r ∈ B from B.min'_mem hb)
      obtain ⟨hrr,hpr⟩ := (mem_primesLT_real (by norm_num : (0:ℝ) ≤ 60001)).mp hrf
      have H : Hleft r ≤ Hleft x := by
        unfold Hleft
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
        intro d hd
        obtain ⟨hdr,hpd⟩ := (mem_primesLT_real (Nat.cast_nonneg (α:=ℝ) r)).mp hd
        apply (mem_primesLT_real hx0.le).mpr
        refine ⟨?_,hpd⟩
        by_contra! hxd
        have hdB : d ∈ B := mem_filter.mpr
          ⟨(mem_primesLT_real (by norm_num)).mpr ⟨hdr.trans hrr,hpd⟩,hxd⟩
        have : (r:ℝ) ≤ d := by exact_mod_cast B.min'_le _ hdB
        linarith
      have hcost := hj r (by exact_mod_cast hx.trans hxr) hrr hpr
      have hlow := (abs_le.mp ((le_max_left _ _).trans hcost)).1
      linarith only [H,hlow,loglog_mono hx1 hxr]
    · have H : Hleft 60001 ≤ Hleft x := by
        unfold Hleft
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
        intro d hd
        obtain ⟨_,hpd⟩ := (mem_primesLT_real (by norm_num : (0:ℝ) ≤ 60001)).mp hd
        apply (mem_primesLT_real hx0.le).mpr
        exact ⟨lt_of_not_ge (fun h ↦ hb ⟨d,mem_filter.mpr ⟨hd,h⟩⟩),hpd⟩
      unfold referenceCenter
      linarith only [H,he,loglog_mono hx1 hr.le]
  · have hhigh := (abs_le.mp ((le_max_right _ _).trans hq)).2
    linarith only [hU,hhigh,loglog_mono hq1 hqx]

/-- The exact S8/S9 suffix fee is valid at every real x from the
retained starting prime onwards, including the analytic tail at 60001. -/
theorem smallEndpointSuffix_bound (h11 : endpointBudget 11 1) {p : ℕ} (hp : p.Prime)
    {x : ℝ} (hx : (p:ℝ) ≤ x) :
    |Hleft x - log (log x) - mertensConstant| ≤ smallEndpointSuffix p := by
  classical
  let m := (jumpCosts p).max' (by exact insert_nonempty ..)
  have hm : 0 ≤ m := (jumpCosts p).le_max' 0 (by simp [jumpCosts])
  have hex : exp 11 ≤ 60001 := by
    have h := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 11
    rw [← exp_nat_mul] at h
    norm_num at h
    linarith
  have tail (y : ℝ) (hy : 60001 ≤ y) :
      |Hleft y - log (log y) - mertensConstant| ≤ 1/(11:ℝ)^3 := by
    have ey := hex.trans hy
    have ly : 11 ≤ log y := (le_log_iff_exp_le ((exp_pos _).trans_le ey)).mpr ey
    exact (h11 y ey).trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by gcongr))
  change _ ≤ 1/(11:ℝ)^3 + m
  by_cases hr : x < 60001
  · have cen := centeredEnvelope_of_jumps hp hm (fun r hpr hrr hrp ↦
      (jumpCosts p).le_max' _ (by
        apply mem_insert_of_mem
        apply mem_image_of_mem
        exact mem_filter.mpr ⟨(mem_primesLT_real (by norm_num)).mpr ⟨hrr,hrp⟩,hpr⟩)) hx hr
    have ha := tail 60001 le_rfl
    change |referenceCenter - mertensConstant| ≤ _ at ha
    calc
      _ = |(Hleft x - log (log x) - referenceCenter) + (referenceCenter - mertensConstant)| := by
        congr 1; ring
      _ ≤ _ := (abs_add_le ..).trans (by linarith only [cen,ha])
  · exact (tail x (le_of_not_gt hr)).trans (by linarith only [hm])

end LegendreP2.Primes
