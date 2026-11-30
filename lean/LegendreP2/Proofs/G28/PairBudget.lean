import LegendreP2.Proofs.G28.PairWindow
import LegendreP2.Interval.Tactic

/-! S7-00 block 53. A fixed secondary Selberg square on m/(qp) gives
a uniform price for the original unpaid marks using their reciprocal
prime mass, cardinality, and an absolute bound for a single weight. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton Finset
noncomputable section

theorem lcmAbs_le_card_sq (sq : SelbergAPI) (S : Finset ℕ) (closed : divClosed S) :
    ∑ l ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) l| ≤ (S.card:ℝ)^2 := by
  let w := selbergCoeff S
  have each (l : ℕ) : |lcmCoeff S w l| ≤ lcmCoeff S (fun d => |w d|) l := by
    unfold lcmCoeff
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    simpa only [abs_mul] using abs_sum_le_sum_abs
      (fun j => w i*w j) (S.filter fun j => Nat.lcm i j = l)
  have group := sq.lcm S (fun d => |w d|) (fun _ => 1)
  simp only [mul_one, ← mul_sum, ← sum_mul] at group
  have sumcap : ∑ d ∈ S, |w d| ≤ (S.card:ℝ) := by
    simpa using sum_le_sum (s := S) (g := fun _ => (1:ℝ)) (sq.optimal S closed).2.1
  calc
    _ ≤ _ := sum_le_sum fun l _ => each l
    _ = (∑ d ∈ S, |w d|)^2 := by rw [←group,pow_two]
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) sumcap 2

theorem remainingMarks_pair_budget (sq : SelbergAPI) (r : BandRow) (n q N : ℕ)
    (S : Finset ℕ) (u E : ℝ) (valid : (r.kernel n).Valid) (hn : 0<n) (hq : 0<q)
    (hard : r.delta = 0) (large : 1<N) (limit : N ≤ q) (hu : 0<u)
    (gain : u ≤ Real.log N) (hE : 0 ≤ E)
    (cap : ∀ p ∈ pairPrimes (r.kernel n) q S, pairWeight (r.kernel n) q S p ≤ E) :
    let P := pairPrimes (r.kernel n) q S
    quotientTotal r n q (remainingMarks (r.kernel n) q S) ≤
      E*((2*n/q)/u * (∑ p ∈ P, (p:ℝ)⁻¹) + P.card*(N:ℝ)^2) := by
  let P := pairPrimes (r.kernel n) q S
  let T := gramSupport N N
  have hN : 1 < (N:ℝ) := by exact_mod_cast large
  have memT (d : ℕ) : d ∈ T ↔ d<N ∧ 0<d ∧ Squarefree d := by
    simp only [T,gramSupport,Nat.ceil_natCast,mem_filter,mem_range]
    exact ⟨fun a => ⟨a.1,a.2.1,a.2.2.1⟩,fun ⟨l,p,s⟩ =>
      ⟨l,p,s,fun _ hd => by exact_mod_cast (Nat.le_of_mem_primeFactors hd).trans_lt l⟩⟩
  have closed : divClosed T := by
    refine ⟨(memT 1).mpr ⟨large,by decide,squarefree_one⟩, fun d hd => ((memT d).mp hd).2,?_⟩
    intro d hd a div
    obtain ⟨lt,pos,sf⟩ := (memT d).mp hd
    exact (memT a).mpr ⟨(Nat.le_of_dvd pos div).trans_lt lt,Nat.pos_of_dvd_of_pos div pos,sf.squarefree_of_dvd div⟩
  have hT : u ≤ gram T := gain.trans (sq.full N hN.le).1
  have cardT : T.card ≤ N := by
    calc
      T.card ≤ (range ⌈(N:ℝ)⌉₊).card := card_le_card (filter_subset _ _)
      _ = _ := by simp
  have normT : (∑ l ∈ lcmSupport T, |lcmCoeff T (selbergCoeff T) l|) ≤ (N:ℝ)^2 :=
    (lcmAbs_le_card_sq sq T closed).trans (pow_le_pow_left₀ (Nat.cast_nonneg T.card)
      (by exact_mod_cast cardT) 2)
  rw [remainingMarks_eq_pairs r n q S valid hq]
  change (∑ p ∈ P, _) ≤ _
  calc
    _ ≤ ∑ p ∈ P, E*((2*n/q)/u*(p:ℝ)⁻¹ + (N:ℝ)^2) := by
      apply sum_le_sum
      intro p pP
      have hp := (mem_filter.mp pP).2.1.pos
      have upper := pairSift_le_gram_norm sq r n (q*p) q T closed hn (Nat.mul_pos hq hp) hard
        (fun d hd a ha => lt_of_lt_of_le ((mem_filter.mp hd).2.2.2 a ha) (by exact_mod_cast limit))
      have main : (2*n/(q*p:ℕ))*(1/gram T) ≤ (2*n/q)/u*(p:ℝ)⁻¹ := by
        have H := one_div_le_one_div_of_le hu hT
        push_cast
        apply (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq
        ring
      have localPrice : quotientTotal r n (q*p) (fun d => siftIndicator d q) ≤
          (2*n/q)/u*(p:ℝ)⁻¹+(N:ℝ)^2 := upper.trans (add_le_add main normT)
      exact (mul_le_mul_of_nonneg_left localPrice (le_max_left _ _)).trans
        (mul_le_mul_of_nonneg_right (cap p pP) (by positivity))
    _ = _ := by simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]; ring

#print axioms lcmAbs_le_card_sq
#print axioms remainingMarks_pair_budget

/-- Actual marked-prime ranges needed by the second square of block 53.
The possible equality at the lower cutoff is included in the charge. -/
theorem markedRange53 (h : LegendreInputs.PrimeEstimates) (ell : ℝ) (P : Finset ℕ)
    (lo : 176 ≤ ell) (hi : ell ≤ 177)
    (mem : ∀ p ∈ P, p.Prime ∧ Real.exp (0.07*ell) ≤ p ∧ (p:ℝ) < Real.exp (0.302*ell)) :
    (∑ p ∈ P, (p:ℝ)⁻¹) ≤ 1.51 ∧ P.card ≤ 10^24 := by
  let a := 0.07*ell
  let b := 0.302*ell
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have ha : 12 ≤ a := by dsimp [a]; linarith
  have el : 0 < ell := by linarith
  have prime_mem {p : ℕ} {y : ℝ} : p ∈ LegendreInputs.primesLT y ↔ (p:ℝ)<y ∧ p.Prime := by
    simp only [LegendreInputs.primesLT,Nat.mem_primesBelow,Nat.lt_ceil]
  have subset : LegendreInputs.primesLT (Real.exp a) ⊆ LegendreInputs.primesLT (Real.exp b) := by
    intro p hp
    exact prime_mem.mpr ⟨(prime_mem.mp hp).1.trans_le (Real.exp_le_exp.mpr hab),(prime_mem.mp hp).2⟩
  have part : P ⊆ LegendreInputs.primesLT (Real.exp b) \ LegendreInputs.primesLT (Real.exp a) := by
    intro p pp
    obtain ⟨pr,l,r⟩ := mem _ pp
    exact mem_sdiff.mpr ⟨prime_mem.mpr ⟨r,pr⟩, fun m => l.not_gt (prime_mem.mp m).1⟩
  have sum := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p:ℝ)⁻¹) part (by intros; positivity)
  rw [sum_sdiff_eq_sub subset] at sum
  change _ ≤ LegendreInputs.Hleft (Real.exp b)-LegendreInputs.Hleft (Real.exp a) at sum
  have le1 (t : ℝ) (ht : 12 ≤ t) := h.h11 _ (Real.exp_le_exp.mpr (show 11 ≤ t by linarith))
  have L := le1 a ha
  have R := le1 b (ha.trans hab)
  simp only [LegendreInputs.center,Real.log_exp] at L R
  have errs (u : ℝ) (hu : 12 ≤ u) : 1/u^3 ≤ (1:ℝ)/12^3 :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hu 3)
  have lr : Real.log b - Real.log a ≤ 1.5 := by
    dsimp [a,b]; rw [Real.log_mul (by norm_num) el.ne',Real.log_mul (by norm_num) el.ne']
    have numerical : Real.log (0.302/0.07) < 1.5 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr
      (by rw [show (0.302/0.07:ℝ)=151/35 by norm_num,show (1.5:ℝ)=3/2 by norm_num]
          interval_cert 24 16)
    rw [Real.log_div (by norm_num) (by norm_num)] at numerical
    linarith
  refine ⟨by linarith only [sum,(abs_le.mp L).1,(abs_le.mp R).2,lr,errs a ha,errs b (ha.trans hab)], ?_⟩
  apply (card_le_card (t := range (10^24)) ?_).trans_eq (card_range _)
  intro p pp
  apply mem_range.mpr
  have up := (mem p pp).2.2.trans_le
    (Real.exp_le_exp.mpr (show 0.302*ell ≤ 54 by linarith))
  have limit : Real.exp 54 < (10:ℝ)^24 := by interval_cert 64 40
  exact_mod_cast up.trans limit

#print axioms markedRange53
end
end LegendreP2.Proofs.G28
