import LegendreP2.Proofs.G15.Products
import LegendreP2.Proofs.G15.Local
import LegendreP2.Proofs.G15.Wheel
import LegendreP2.Proofs.G16.F2c
import LegendreP2.Selberg.Quadratic

/-! S8 PHASE8 §2 「平移平均的一阶矩」: the smoothed lattice error of the complete Selberg
square, with the four wheel primes 2,3,5,7 merged *with their signs* before any absolute
value is taken.  For fixed inversion indices `u,v` the lcm–fiber is the signed prime product
of G15 `local_fiber`.  Its divisors split as (divisor of 210) × (divisor prime to 210); the
first factor is summed inside G16 `phase_block` at the modulus `q*l`, only the second one is
bounded termwise.  The result replaces the kernel `∏ sharedDiscount` of the absolute first
moment (G15 `wheel_classes`) by the certified primitive oscillation `K d e` of the sixteen
wheel classes. -/

noncomputable section
namespace LegendreP2.Proofs.K2.PhaseMoment
open Finset ArithmeticFunction LegendreP2.Skeleton LegendreP2.Proofs.G15
open scoped ArithmeticFunction.Moebius

/-! ### The Gram-normalised lcm coefficient (S7 JOINT_PROOF (1); as in G15 `Expansion`) -/

private theorem moebius_quotient_mul {d u : ℕ} (hu : Squarefree u) (hd : d ∣ u) :
    (μ (u / d) : ℝ) * (μ u : ℝ) = μ d := by
  have h := Nat.mul_div_cancel' hd
  have hc : d.Coprime (u / d) := Nat.coprime_of_squarefree_mul (by rwa [h])
  have hprod : μ u = μ d * μ (u / d) := (congrArg (fun n : ℕ => μ n) h.symm).trans (isMultiplicative_moebius.map_mul_of_coprime hc)
  have hsq : (μ (u / d) : ℝ)^2 = 1 := by
    exact_mod_cast moebius_sq_eq_one_of_squarefree
      (hu.squarefree_of_dvd (Nat.div_dvd_of_dvd hd))
  rw [hprod, Int.cast_mul]
  linear_combination (μ d : ℝ) * hsq

private def entry (d u : ℕ) : ℝ :=
  if d ∣ u then signedDivisor d / (u.totient : ℝ) else 0

private theorem gram_mul_coeff (S : Finset ℕ) (hS : divClosed S) (d : ℕ) :
    gram S * selbergCoeff S d = ∑ u ∈ S, entry d u := by
  have hg : 0 < gram S := by
    apply sum_pos' (fun k _ => by positivity)
    exact ⟨1, hS.1, by simp⟩
  unfold entry selbergCoeff
  rw [← sum_filter, mul_left_comm, mul_sum, mul_sum]
  apply sum_congr rfl
  intro u hu
  rcases mem_filter.mp hu with ⟨hu, hd⟩
  rw [moebius_quotient_mul (hS.2.1 u hu).2 hd]
  simp only [signedDivisor, div_eq_mul_inv, mul_inv]
  field_simp [hg.ne']

private theorem sum_comm_three (T U V : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ t ∈ T, ∑ u ∈ U, ∑ v ∈ V, f t u v) =
      ∑ u ∈ U, ∑ v ∈ V, ∑ t ∈ T, f t u v := by
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_comm

private theorem divisor_entries (S : Finset ℕ) (hS : divClosed S) {u v : ℕ}
    (hu : u ∈ S) (hv : v ∈ S) (m : ℕ) :
    (∑ d ∈ S, ∑ e ∈ S, if Nat.lcm d e = m then entry d u * entry e v else 0) =
      localFiber u v m / ((u.totient : ℝ) * v.totient) := by
  have hfilt (k : ℕ) (hk : k ∈ S) := LegendreP2.Selberg.filter_dvd_eq_divisors
    S hS.2.2 hk (hS.2.1 k hk).1.ne'
  simp only [localFiber, ← hfilt _ hu, ← hfilt _ hv, sum_filter, sum_div]
  apply sum_congr rfl
  intro d hd
  by_cases hdu : d ∣ u
  · simp only [hdu, ite_true, sum_div]
    apply sum_congr rfl
    intro e he
    by_cases hev : e ∣ v <;> by_cases hm : Nat.lcm d e = m <;>
      simp [entry, hdu, hev, hm, div_mul_div_comm]
  · simp [entry, hdu]

theorem scaled_lcm_coeff (S : Finset ℕ) (hS : divClosed S) (m : ℕ) :
    (gram S)^2 * lcmCoeff S (selbergCoeff S) m =
      ∑ u ∈ S, ∑ v ∈ S, localFiber u v m / ((u.totient : ℝ) * v.totient) := by
  classical
  let term (d e u v : ℕ) := if Nat.lcm d e = m then entry d u * entry e v else 0
  calc
    _ = ∑ d ∈ S, ∑ e ∈ S, ∑ u ∈ S, ∑ v ∈ S, term d e u v := by
      simp only [lcmCoeff, sum_filter, mul_sum]
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro e he
      by_cases hl : Nat.lcm d e = m
      · simp only [term, hl, ite_true]
        rw [show (gram S)^2 * (selbergCoeff S d * selbergCoeff S e) =
              (gram S * selbergCoeff S d) * (gram S * selbergCoeff S e) by ring,
          gram_mul_coeff S hS, gram_mul_coeff S hS, sum_mul]
        simp only [mul_sum]
      · simp [term, hl]
    _ = ∑ d ∈ S, ∑ u ∈ S, ∑ v ∈ S, ∑ e ∈ S, term d e u v :=
      sum_congr rfl fun d _ => sum_comm_three S S S _
    _ = ∑ u ∈ S, ∑ v ∈ S, ∑ d ∈ S, ∑ e ∈ S, term d e u v :=
      sum_comm_three S S S _
    _ = _ := sum_congr rfl fun u hu => sum_congr rfl fun v hv =>
      divisor_entries S hS hu hv m

/-! ### Elementary divisor bookkeeping -/

theorem lcm_squarefree {u v : ℕ} (hu : Squarefree u) (hv : Squarefree v) :
    Squarefree (u.lcm v) := by
  apply Nat.squarefree_of_factorization_le_one (Nat.lcm_ne_zero hu.ne_zero hv.ne_zero)
  intro p
  rw [Nat.factorization_lcm hu.ne_zero hv.ne_zero]
  exact sup_le (hu.natFactorization_le_one p) (hv.natFactorization_le_one p)

theorem lcm_primes {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (u.lcm v).primeFactors = u.primeFactors ∪ v.primeFactors := by
  ext p
  by_cases hp : p.Prime
  · simp [Nat.mem_primeFactors, hu, hv, Nat.lcm_ne_zero hu hv, hp, hp.dvd_lcm]
  · simp [Nat.mem_primeFactors, hp]

theorem sum_divisor_products (n : ℕ) (hn : Squarefree n) (f : ℕ → ℝ) :
    (∑ d ∈ n.divisors, ∏ p ∈ d.primeFactors, f p) = ∏ p ∈ n.primeFactors, (1 + f p) := by
  rw [Finset.prod_one_add]
  apply Finset.sum_nbij' Nat.primeFactors (fun t => ∏ p ∈ t, p)
  · intro d hd
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hn.ne_zero)
  · intro t ht
    refine Nat.mem_divisors.mpr ⟨?_, hn.ne_zero⟩
    conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hn]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp ht)
  · intro d hd
    exact Nat.prod_primeFactors_of_squarefree (hn.squarefree_of_dvd (Nat.mem_divisors.mp hd).1)
  · intro t ht
    exact Nat.primeFactors_prod fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp ht hp)
  · intro _ _
    rfl

theorem classWeight_mul_totient (j u : ℕ) (hu : Squarefree u) :
    classWeight j u * (u.totient : ℝ) = ∏ p ∈ u.primeFactors, (1 + (p : ℝ) ^ (j+1)) := by
  have hφ : u.totient = ∏ p ∈ u.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hu,
      Nat.div_self (Nat.pos_of_ne_zero hu.ne_zero), one_mul]
  rw [classWeight, hφ, Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp1 := (Nat.prime_of_mem_primeFactors hp).one_lt
  have hpr : 1 < (p : ℝ) := by exact_mod_cast hp1
  rw [Nat.cast_sub hp1.le, Nat.cast_one, div_mul_cancel₀ _ (by linarith)]

theorem product_overlap (A B : Finset ℕ) (f : ℕ → ℝ) :
    (∏ p ∈ A ∪ B, (if p ∈ A ∩ B then (f p)^2 else f p)) =
    (∏ p ∈ A, f p) * ∏ p ∈ B, f p := by
  classical
  rw [← Finset.prod_union_inter]
  have h : (A ∪ B).filter (· ∈ A ∩ B) = A ∩ B := by ext; simp; tauto
  conv_rhs => rhs; rw [← h, Finset.prod_filter]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  split_ifs <;> ring

/-- Divisors of a product of coprime numbers. -/
theorem sum_divisors_coprime_mul {a b : ℕ} (hab : a.Coprime b) (ha : a ≠ 0) (hb : b ≠ 0)
    (f : ℕ → ℝ) :
    ∑ m ∈ (a*b).divisors, f m = ∑ x ∈ a.divisors, ∑ y ∈ b.divisors, f (x*y) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij' (fun xy _ => xy.1*xy.2) (fun m _ => (m.gcd a, m.gcd b)) ?_ ?_ ?_ ?_ ?_
  · intro xy h
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp h
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors h1)
      (Nat.dvd_of_mem_divisors h2), Nat.mul_ne_zero ha hb⟩
  · intro m _
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, ha⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hb⟩⟩
  · intro xy h
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp h
    have hx := Nat.dvd_of_mem_divisors h1
    have hy := Nat.dvd_of_mem_divisors h2
    have c1 : (xy.2).Coprime a := (Nat.Coprime.coprime_dvd_left hy hab.symm)
    have c2 : (xy.1).Coprime b := (Nat.Coprime.coprime_dvd_left hx hab)
    apply Prod.ext
    · change (xy.1*xy.2).gcd a = xy.1
      rw [Nat.Coprime.gcd_mul_right_cancel _ c1]
      exact Nat.gcd_eq_left hx
    · change (xy.1*xy.2).gcd b = xy.2
      rw [Nat.Coprime.gcd_mul_left_cancel _ c2]
      exact Nat.gcd_eq_left hy
  · intro m hm
    change m.gcd a * m.gcd b = m
    rw [← Nat.Coprime.gcd_mul _ hab]
    exact Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hm)
  · intro _ _
    rfl

theorem sq210 : Squarefree 210 := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have hle : p*p ≤ 210 := Nat.le_of_dvd (by norm_num) hdvd
  have hp15 : p < 15 := by nlinarith
  interval_cases p <;> first | exact absurd hdvd (by decide) | exact absurd hp (by decide)

/-! ### Local coefficients -/

/-- Type of a wheel prime for the pair of classes `(d,e)`: shared, single or absent. -/
def tau (d e p : ℕ) : ℝ :=
  if p ∈ d.primeFactors ∩ e.primeFactors then (p:ℝ)*((p:ℝ)-2)
  else if p ∈ d.primeFactors ∪ e.primeFactors then -(p:ℝ) else 0

/-- Signed wheel polynomial of the class pair, as a function on the divisors of 210. -/
def wheelCoef (d e x : ℕ) : ℝ := ∏ p ∈ x.primeFactors, tau d e p

/-- The signed lcm fiber of G15 `local_fiber` on a divisor of `lcm u v`. -/
def fiberCoef (u v m : ℕ) : ℝ := ∏ p ∈ m.primeFactors, localMark u v p

/-- Certified oscillation of the periodic primitive of the merged wheel sawtooth. -/
def PrimitiveCap (d e : ℕ) (K : ℝ) : Prop :=
  ∀ i ≤ 210, ∀ j ≤ 210, ∀ b c : Bool,
    |phasePrimitive 210 (wheelCoef d e) (phaseTest 210 (wheelCoef d e) i b) -
      phasePrimitive 210 (wheelCoef d e) (phaseTest 210 (wheelCoef d e) j c)| ≤ K

theorem PrimitiveCap.nonneg {d e : ℕ} {K : ℝ} (h : PrimitiveCap d e K) : 0 ≤ K := by
  have := h 0 (by norm_num) 0 (by norm_num) false false
  simpa using this

/-- Crude hard-window amplitude; only its finiteness is used. -/
theorem edge_cap (M : ℕ) (a : ℕ → ℝ) (i j : ℕ) (b c : Bool) :
    |phaseEdge M a i b - phaseEdge M a j c| ≤ 3 * ∑ d ∈ M.divisors, |a d| := by
  have one (i : ℕ) (b : Bool) : |phaseEdge M a i b| ≤ (3/2) * ∑ d ∈ M.divisors, |a d| := by
    unfold phaseEdge
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
    rw [abs_mul, mul_comm (3/2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h0 := Int.fract_nonneg ((i:ℝ)/d)
    have h1 := (Int.fract_lt_one ((i:ℝ)/d)).le
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  calc _ ≤ |phaseEdge M a i b| + |phaseEdge M a j c| := abs_sub _ _
    _ ≤ _ := by linarith [one i b, one j c]

theorem fiberCoef_mul (u v : ℕ) {x y : ℕ} (hxy : x.Coprime y) (hx : x ≠ 0) (hy : y ≠ 0) :
    fiberCoef u v (x*y) = fiberCoef u v x * fiberCoef u v y := by
  unfold fiberCoef
  rw [Nat.primeFactors_mul hx hy, prod_union hxy.disjoint_primeFactors]

private theorem mem_gcd_wheel {u p : ℕ} (hu : u ≠ 0) (hp : p.Prime) (h : p ∣ 210) :
    p ∈ (u.gcd 210).primeFactors ↔ p ∈ u.primeFactors := by
  simp [Nat.mem_primeFactors, hp, hu, Nat.dvd_gcd_iff, h]

/-- On divisors of the wheel part the fiber only sees the two residue classes. -/
theorem fiberCoef_wheel {u v x : ℕ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hx : x ∣ (u.lcm v).gcd 210) :
    fiberCoef u v x = wheelCoef (u.gcd 210) (v.gcd 210) x := by
  have hx0 : x ≠ 0 := fun h => by
    rw [h] at hx
    exact (Nat.gcd_ne_zero_right (by norm_num)) (Nat.eq_zero_of_zero_dvd hx)
  apply prod_congr rfl
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  have px : p ∣ x := Nat.dvd_of_mem_primeFactors hp
  have p210 : p ∣ 210 := px.trans (hx.trans (Nat.gcd_dvd_right _ _))
  have plcm : p ∣ u.lcm v := px.trans (hx.trans (Nat.gcd_dvd_left _ _))
  have hor : p ∈ u.primeFactors ∪ v.primeFactors := by
    rw [← lcm_primes hu hv]
    exact Nat.mem_primeFactors.mpr ⟨pp, plcm, Nat.lcm_ne_zero hu hv⟩
  have eu := mem_gcd_wheel hu pp p210
  have ev := mem_gcd_wheel hv pp p210
  unfold localMark tau
  simp only [mem_inter, mem_union, eu, ev]
  by_cases h : p ∈ u.primeFactors ∧ p ∈ v.primeFactors
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_pos (mem_union.mp hor)]

/-- Outside the wheel part of the lcm the class polynomial has a vanishing factor. -/
theorem wheelCoef_outside {u v x : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ∣ 210)
    (hnot : ¬ x ∣ (u.lcm v).gcd 210) : wheelCoef (u.gcd 210) (v.gcd 210) x = 0 := by
  by_contra hne
  apply hnot
  have hxsq : Squarefree x := sq210.squarefree_of_dvd hx
  refine Nat.dvd_gcd ?_ hx
  rw [← Nat.prod_primeFactors_of_squarefree hxsq]
  apply Finset.prod_primes_dvd
  · exact fun p hp => (Nat.prime_of_mem_primeFactors hp).prime
  · intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have p210 : p ∣ 210 := (Nat.dvd_of_mem_primeFactors hp).trans hx
    have hz : tau (u.gcd 210) (v.gcd 210) p ≠ 0 := fun h0 =>
      hne (Finset.prod_eq_zero hp h0)
    have hmem : p ∈ (u.gcd 210).primeFactors ∪ (v.gcd 210).primeFactors := by
      by_contra hno
      apply hz
      unfold tau
      rw [if_neg (fun h => hno (mem_union_left _ (mem_inter.mp h).1)), if_neg hno]
    rcases mem_union.mp hmem with h | h
    · exact (Nat.dvd_of_mem_primeFactors ((mem_gcd_wheel hu pp p210).mp h)).trans
        (Nat.dvd_lcm_left u v)
    · exact (Nat.dvd_of_mem_primeFactors ((mem_gcd_wheel hv pp p210).mp h)).trans
        (Nat.dvd_lcm_right u v)

/-! ### One pair of inversion indices -/

/-- The wheel part is summed with signs inside `phase_block`; the cofactor `l` prime to 210
only enlarges the modulus. -/
theorem fiber_phase (u v : ℕ) (hu : Squarefree u) (hv : Squarefree v) (x h q δ K : ℝ)
    (hq : 0 < q) (hh : 0 < h) (hδ : 0 < δ ∧ δ ≤ 1/2)
    (hK : PrimitiveCap (u.gcd 210) (v.gcd 210) K) :
    |∑ m ∈ (u.lcm v).divisors, fiberCoef u v m * latticeError x h (q*m) 0 δ| ≤
      (2*K*q/(δ*h)) * ∑ l ∈ ((u.lcm v) / (u.lcm v).gcd 210).divisors,
        (l:ℝ) * |fiberCoef u v l| := by
  have hu0 := hu.ne_zero
  have hv0 := hv.ne_zero
  have hsq : Squarefree (u.lcm v) := lcm_squarefree hu hv
  obtain ⟨w, hwdef⟩ : ∃ w, w = (u.lcm v).gcd 210 := ⟨_, rfl⟩
  obtain ⟨l0, hl0def⟩ : ∃ l0, l0 = (u.lcm v) / w := ⟨_, rfl⟩
  have hwdvd : w ∣ u.lcm v := hwdef ▸ Nat.gcd_dvd_left _ _
  have hw : w * l0 = u.lcm v := by rw [hl0def]; exact Nat.mul_div_cancel' hwdvd
  have hcop : w.Coprime l0 := Nat.coprime_of_squarefree_mul (by rwa [hw])
  have hw0 : w ≠ 0 := fun h0 => hsq.ne_zero (by rw [← hw, h0, zero_mul])
  have hl00 : l0 ≠ 0 := fun h0 => hsq.ne_zero (by rw [← hw, h0, mul_zero])
  rw [← hwdef, ← hl0def]
  rw [← hw, sum_divisors_coprime_mul hcop hw0 hl00, sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun l hl => ?_
  have hldvd := Nat.dvd_of_mem_divisors hl
  have hl0 : l ≠ 0 := fun h0 => hl00 (Nat.eq_zero_of_zero_dvd (h0 ▸ hldvd))
  have hlpos : (0:ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl0)
  let a := wheelCoef (u.gcd 210) (v.gcd 210)
  have key := G16.phase_block 210 a (3 * ∑ d ∈ (210:ℕ).divisors, |a d|) K x h (q*l) δ
    (by norm_num) (mul_pos hq hlpos) hh ⟨hδ.1.le, hδ.2⟩
    (fun i _ j _ b c => edge_cap 210 a i j b c) hK
  rw [if_neg hδ.1.ne'] at key
  have inner : (∑ y ∈ w.divisors, fiberCoef u v (y*l) * latticeError x h (q*((y*l : ℕ):ℝ)) 0 δ) =
      fiberCoef u v l * ∑ d ∈ (210:ℕ).divisors, a d * latticeError x h (q*l*d) 0 δ := by
    have hsub : w.divisors ⊆ (210:ℕ).divisors := by
      intro y hy
      exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hy).trans
        (hwdef ▸ Nat.gcd_dvd_right _ _), by norm_num⟩
    rw [← Finset.sum_subset hsub, mul_sum]
    · apply sum_congr rfl
      intro y hy
      have hyd := Nat.dvd_of_mem_divisors hy
      have hy0 : y ≠ 0 := fun h0 => hw0 (Nat.eq_zero_of_zero_dvd (h0 ▸ hyd))
      have hc : y.Coprime l := Nat.Coprime.coprime_dvd_left hyd (hcop.coprime_dvd_right hldvd)
      rw [fiberCoef_mul u v hc hy0 hl0, fiberCoef_wheel hu0 hv0 (hwdef ▸ hyd)]
      have e : q*((y*l : ℕ):ℝ) = q*l*y := by push_cast; ring
      rw [e]
      ring
    · intro y hy hnot
      have hyd : y ∣ 210 := Nat.dvd_of_mem_divisors hy
      have hn : ¬ y ∣ (u.lcm v).gcd 210 := fun hdv =>
        hnot (Nat.mem_divisors.mpr ⟨hwdef ▸ hdv, hw0⟩)
      change wheelCoef (u.gcd 210) (v.gcd 210) y * _ = 0
      rw [wheelCoef_outside hu0 hv0 hyd hn, zero_mul]
  rw [inner, abs_mul]
  calc |fiberCoef u v l| * |∑ d ∈ (210:ℕ).divisors, a d * latticeError x h (q*l*d) 0 δ|
      ≤ |fiberCoef u v l| * (2*K*(q*l)/(δ*h)) :=
        mul_le_mul_of_nonneg_left (key.trans (min_le_right _ _)) (abs_nonneg _)
    _ = (2*K*q/(δ*h)) * ((l:ℝ) * |fiberCoef u v l|) := by ring

/-! ### The cofactor prime to the wheel -/

/-- Norm of a wheel class in the first-moment kernel. -/
def wheelNorm (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, (1 + (p:ℝ)^2)

theorem wheelNorm_pos (d : ℕ) : 0 < wheelNorm d := prod_pos fun p _ => by positivity

private theorem cofactor_primes {u v : ℕ} (hu : Squarefree u) (hv : Squarefree v) :
    ((u.lcm v) / (u.lcm v).gcd 210).primeFactors =
      (u.primeFactors \ (210:ℕ).primeFactors) ∪ (v.primeFactors \ (210:ℕ).primeFactors) := by
  have hu0 := hu.ne_zero
  have hv0 := hv.ne_zero
  have hsq : Squarefree (u.lcm v) := lcm_squarefree hu hv
  obtain ⟨w, hwdef⟩ : ∃ w, w = (u.lcm v).gcd 210 := ⟨_, rfl⟩
  obtain ⟨l0, hl0def⟩ : ∃ l0, l0 = (u.lcm v) / w := ⟨_, rfl⟩
  have hwdvd : w ∣ u.lcm v := hwdef ▸ Nat.gcd_dvd_left _ _
  have hw : w * l0 = u.lcm v := by rw [hl0def]; exact Nat.mul_div_cancel' hwdvd
  have hcop : w.Coprime l0 := Nat.coprime_of_squarefree_mul (by rwa [hw])
  have hl00 : l0 ≠ 0 := fun h0 => hsq.ne_zero (by rw [← hw, h0, mul_zero])
  rw [← hwdef, ← hl0def]
  ext p
  simp only [mem_union, mem_sdiff]
  constructor
  · intro hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have pl : p ∣ l0 := Nat.dvd_of_mem_primeFactors hp
    have plcm : p ∣ u.lcm v := hw ▸ Dvd.dvd.mul_left pl w
    have hnot : p ∉ (210:ℕ).primeFactors := by
      intro h210
      have pw : p ∣ w := hwdef ▸ Nat.dvd_gcd plcm (Nat.dvd_of_mem_primeFactors h210)
      have h1 : p ∣ w.gcd l0 := Nat.dvd_gcd pw pl
      rw [hcop.gcd_eq_one] at h1
      exact pp.not_dvd_one h1
    have hmem : p ∈ u.primeFactors ∪ v.primeFactors := by
      rw [← lcm_primes hu0 hv0]
      exact Nat.mem_primeFactors.mpr ⟨pp, plcm, hsq.ne_zero⟩
    rcases mem_union.mp hmem with h | h
    · exact Or.inl ⟨h, hnot⟩
    · exact Or.inr ⟨h, hnot⟩
  · intro hp
    have hmem : p ∈ u.primeFactors ∪ v.primeFactors := by
      rcases hp with h | h
      · exact mem_union_left _ h.1
      · exact mem_union_right _ h.1
    have hnot : p ∉ (210:ℕ).primeFactors := by rcases hp with h | h <;> exact h.2
    rw [← lcm_primes hu0 hv0] at hmem
    have pp := Nat.prime_of_mem_primeFactors hmem
    have plcm : p ∣ w * l0 := hw ▸ Nat.dvd_of_mem_primeFactors hmem
    rcases pp.dvd_mul.mp plcm with pw | pl
    · exact absurd (Nat.mem_primeFactors.mpr ⟨pp, pw.trans (hwdef ▸ Nat.gcd_dvd_right _ _),
        by norm_num⟩) hnot
    · exact Nat.mem_primeFactors.mpr ⟨pp, pl, hl00⟩

/-- Termwise first moment of the part of the fiber prime to 210. -/
theorem cofactor_sum (u v : ℕ) (hu : Squarefree u) (hv : Squarefree v) :
    ∑ l ∈ ((u.lcm v) / (u.lcm v).gcd 210).divisors, (l:ℝ) * |fiberCoef u v l| ≤
      (∏ p ∈ u.primeFactors \ (210:ℕ).primeFactors, (1 + (p:ℝ)^2)) *
        ∏ p ∈ v.primeFactors \ (210:ℕ).primeFactors, (1 + (p:ℝ)^2) := by
  have hl0sq : Squarefree ((u.lcm v) / (u.lcm v).gcd 210) :=
    (lcm_squarefree hu hv).squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  have step : ∀ l ∈ ((u.lcm v) / (u.lcm v).gcd 210).divisors, (l:ℝ) * |fiberCoef u v l| =
      ∏ p ∈ l.primeFactors, ((p:ℝ) * |localMark u v p|) := by
    intro l hl
    have hlsq := hl0sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hl)
    rw [prod_mul_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hlsq, fiberCoef,
      abs_prod]
  rw [sum_congr rfl step, sum_divisor_products _ hl0sq, cofactor_primes hu hv,
    ← product_overlap _ _ (fun p : ℕ => 1 + (p:ℝ)^2)]
  apply Finset.prod_le_prod₀
  · intro p _
    positivity
  · intro p hp
    have hnot : p ∉ (210:ℕ).primeFactors := by
      rcases mem_union.mp hp with h | h <;> exact (mem_sdiff.mp h).2
    have pp : p.Prime := by
      rcases mem_union.mp hp with h | h <;> exact Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast pp.two_le
    unfold localMark
    by_cases hb : p ∈ (u.primeFactors \ (210:ℕ).primeFactors) ∩ (v.primeFactors \ (210:ℕ).primeFactors)
    · have hin : p ∈ u.primeFactors ∩ v.primeFactors :=
        mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hb).1).1, (mem_sdiff.mp (mem_inter.mp hb).2).1⟩
      rw [if_pos hb, if_pos hin, abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
      nlinarith [mul_nonneg (pow_nonneg (by linarith : (0:ℝ) ≤ p) 3) (by linarith : (0:ℝ) ≤ (p:ℝ) - 1),
        sq_nonneg (p:ℝ)]
    · have hnin : ¬ p ∈ u.primeFactors ∩ v.primeFactors := by
        intro hin
        exact hb (mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hin).1, hnot⟩,
          mem_sdiff.mpr ⟨(mem_inter.mp hin).2, hnot⟩⟩)
      rw [if_neg hb, if_neg hnin, abs_neg, abs_of_nonneg (by linarith : (0:ℝ) ≤ p)]
      exact le_of_eq (by ring)

theorem wheel_split (u : ℕ) (hu : Squarefree u) :
    (∏ p ∈ u.primeFactors \ (210:ℕ).primeFactors, (1 + (p:ℝ)^2)) =
      classWeight 1 u * (u.totient:ℝ) / wheelNorm (u.gcd 210) := by
  have hcw := classWeight_mul_totient 1 u hu
  simp only [Nat.reduceAdd] at hcw
  rw [hcw, wheelNorm, Nat.primeFactors_gcd hu.ne_zero (by norm_num)]
  have hpos : (0:ℝ) < ∏ p ∈ u.primeFactors ∩ (210:ℕ).primeFactors, (1 + (p:ℝ)^2) :=
    Finset.prod_pos fun p _ => by positivity
  rw [eq_div_iff hpos.ne', mul_comm]
  exact prod_inter_mul_prod_sdiff _ _ _

private theorem sum_by_wheel (S : Finset ℕ) (f g : ℕ → ℝ) :
    (∑ u ∈ S, f u * g (u.gcd 210)) =
      ∑ d ∈ (210 : ℕ).divisors, (∑ u ∈ S.filter (fun u => u.gcd 210 = d), f u) * g d := by
  have h (u : ℕ) (_ : u ∈ S) : u.gcd 210 ∈ (210 : ℕ).divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, by decide⟩
  rw [← sum_fiberwise_of_maps_to h (fun u => f u * g (u.gcd 210))]
  apply sum_congr rfl
  intro d _
  rw [sum_mul]
  exact sum_congr rfl fun u hu => by rw [(mem_filter.mp hu).2]

/-! ### The complete square -/

/-- One pair `u,v` of the double inversion, normalised by `φ(u)φ(v)`. -/
theorem pair_phase (S : Finset ℕ) (hS : divClosed S) {u v : ℕ} (hu : u ∈ S) (hv : v ∈ S)
    (x h q δ K : ℝ) (hq : 0 < q) (hh : 0 < h) (hδ : 0 < δ ∧ δ ≤ 1/2)
    (hK : PrimitiveCap (u.gcd 210) (v.gcd 210) K) :
    |∑ m ∈ lcmSupport S, localFiber u v m / ((u.totient : ℝ) * v.totient) *
        latticeError x h (q*m) 0 δ| ≤
      (2*q/(δ*h)) * (classWeight 1 u * (classWeight 1 v *
        (K / (wheelNorm (u.gcd 210) * wheelNorm (v.gcd 210))))) := by
  classical
  have husq := (hS.2.1 u hu).2
  have hvsq := (hS.2.1 v hv).2
  have hφu : (0:ℝ) < u.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (hS.2.1 u hu).1)
  have hφv : (0:ℝ) < v.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (hS.2.1 v hv).1)
  let g : ℕ → ℝ := fun m => localFiber u v m / ((u.totient : ℝ) * v.totient) *
    latticeError x h (q*m) 0 δ
  have zeroOut : ∀ m, m ∉ (u.lcm v).divisors → g m = 0 := by
    intro m hm
    have hnd : ¬ m ∣ u.lcm v := fun hd =>
      hm (Nat.mem_divisors.mpr ⟨hd, (lcm_squarefree husq hvsq).ne_zero⟩)
    simp only [g, local_fiber u v m husq hvsq, if_neg hnd, zero_div, zero_mul]
  have zeroSupp : ∀ m, m ∉ lcmSupport S → g m = 0 := by
    intro m hm
    have hz : localFiber u v m = 0 := by
      unfold localFiber
      refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
      rw [if_neg]
      intro hl
      apply hm
      exact mem_image.mpr ⟨(a, b), mem_product.mpr
        ⟨hS.2.2 u hu a (Nat.dvd_of_mem_divisors ha), hS.2.2 v hv b (Nat.dvd_of_mem_divisors hb)⟩, hl⟩
    simp only [g, hz, zero_div, zero_mul]
  have e1 : ∑ m ∈ lcmSupport S, g m = ∑ m ∈ lcmSupport S ∪ (u.lcm v).divisors, g m :=
    sum_subset subset_union_left fun m _ hm => zeroSupp m hm
  have e2 : ∑ m ∈ (u.lcm v).divisors, g m = ∑ m ∈ lcmSupport S ∪ (u.lcm v).divisors, g m :=
    sum_subset subset_union_right fun m _ hm => zeroOut m hm
  have e3 : ∑ m ∈ (u.lcm v).divisors, g m =
      (∑ m ∈ (u.lcm v).divisors, fiberCoef u v m * latticeError x h (q*m) 0 δ) /
        ((u.totient : ℝ) * v.totient) := by
    rw [sum_div]
    apply sum_congr rfl
    intro m hm
    simp only [g, local_fiber u v m husq hvsq, if_pos (Nat.dvd_of_mem_divisors hm)]
    unfold fiberCoef localMark
    ring
  change |∑ m ∈ lcmSupport S, g m| ≤ _
  rw [e1, ← e2, e3, abs_div, abs_of_pos (mul_pos hφu hφv), div_le_iff₀ (mul_pos hφu hφv)]
  have hK0 := hK.nonneg
  have hfac : 0 ≤ 2*K*q/(δ*h) := by
    have := hδ.1
    positivity
  calc _ ≤ (2*K*q/(δ*h)) * ∑ l ∈ ((u.lcm v) / (u.lcm v).gcd 210).divisors,
        (l:ℝ) * |fiberCoef u v l| := fiber_phase u v husq hvsq x h q δ K hq hh hδ hK
    _ ≤ (2*K*q/(δ*h)) * ((classWeight 1 u * (u.totient:ℝ) / wheelNorm (u.gcd 210)) *
        (classWeight 1 v * (v.totient:ℝ) / wheelNorm (v.gcd 210))) := by
      rw [← wheel_split u husq, ← wheel_split v hvsq]
      exact mul_le_mul_of_nonneg_left (cofactor_sum u v husq hvsq) hfac
    _ = _ := by
      have n1 := (wheelNorm_pos (u.gcd 210)).ne'
      have n2 := (wheelNorm_pos (v.gcd 210)).ne'
      have := hδ.1.ne'
      field_simp

/-- PHASE8 first-moment estimate of the smoothed remainder of the optimal square:
the wheel primes enter through the certified primitive oscillations `K d e`. -/
theorem phase_merged (S : Finset ℕ) (hS : divClosed S) (x h q δ : ℝ)
    (hq : 0 < q) (hh : 0 < h) (hδ : 0 < δ ∧ δ ≤ 1/2) (K : ℕ → ℕ → ℝ)
    (hK : ∀ d ∈ (210:ℕ).divisors, ∀ e ∈ (210:ℕ).divisors, PrimitiveCap d e (K d e)) :
    (gram S)^2 * |∑ m ∈ lcmSupport S, lcmCoeff S (selbergCoeff S) m *
        latticeError x h (q*m) 0 δ| ≤
      (2*q/(δ*h)) * ∑ d ∈ (210:ℕ).divisors, ∑ e ∈ (210:ℕ).divisors,
        classMass S 1 d * classMass S 1 e * (K d e / (wheelNorm d * wheelNorm e)) := by
  classical
  have hgd (u : ℕ) : u.gcd 210 ∈ (210:ℕ).divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, by norm_num⟩
  let F : ℕ → ℕ → ℝ := fun d e => K d e / (wheelNorm d * wheelNorm e)
  have expand : (gram S)^2 * (∑ m ∈ lcmSupport S, lcmCoeff S (selbergCoeff S) m *
      latticeError x h (q*m) 0 δ) =
      ∑ u ∈ S, ∑ v ∈ S, ∑ m ∈ lcmSupport S, localFiber u v m / ((u.totient : ℝ) * v.totient) *
        latticeError x h (q*m) 0 δ := by
    rw [mul_sum, ← sum_comm_three]
    apply sum_congr rfl
    intro m _
    rw [← mul_assoc, scaled_lcm_coeff S hS m, sum_mul]
    exact sum_congr rfl fun u _ => sum_mul _ _ _
  rw [← abs_of_nonneg (sq_nonneg (gram S)), ← abs_mul, expand]
  have hfac : 0 ≤ 2*q/(δ*h) := by
    have := hδ.1
    positivity
  calc _ ≤ ∑ u ∈ S, ∑ v ∈ S, (2*q/(δ*h)) * (classWeight 1 u * (classWeight 1 v *
          F (u.gcd 210) (v.gcd 210))) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_)
        exact pair_phase S hS hu hv x h q δ _ hq hh hδ (hK _ (hgd u) _ (hgd v))
    _ = (2*q/(δ*h)) * ∑ u ∈ S, classWeight 1 u * ∑ v ∈ S, classWeight 1 v *
          F (u.gcd 210) (v.gcd 210) := by
        simp only [mul_sum]
    _ = (2*q/(δ*h)) * ∑ d ∈ (210:ℕ).divisors, classMass S 1 d *
          ∑ e ∈ (210:ℕ).divisors, classMass S 1 e * F d e := by
        congr 1
        have inner (d : ℕ) : (∑ v ∈ S, classWeight 1 v * F d (v.gcd 210)) =
            ∑ e ∈ (210:ℕ).divisors, classMass S 1 e * F d e :=
          sum_by_wheel S (classWeight 1) (F d)
        simp only [inner]
        exact sum_by_wheel S (classWeight 1)
          (fun d => ∑ e ∈ (210:ℕ).divisors, classMass S 1 e * F d e)
    _ = _ := by simp only [mul_sum, mul_assoc, F]

#print axioms phase_merged
end LegendreP2.Proofs.K2.PhaseMoment
