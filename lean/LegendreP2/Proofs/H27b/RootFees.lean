import LegendreP2.Proofs.H27b.RootChecker
import LegendreP2.Proofs.H27b.RootPrime
import LegendreP2.Proofs.H27b.FiniteCert
import LegendreP2.Proofs.H27b.FinitePayment

/-! S5 ASSEMBLY §§2,4. Apply the closed Fourier slab price to an occupied
prime band with an arbitrary even frequency cutoff. Sum the normalized
fees once per block, including bands with no primes. -/
noncomputable section
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27 Finset

def finiteRootCheck (r : BandRow) (right : ℚ) (c : S5Cell) (q : RootQuote) : Bool :=
  decide (0 < c.lo ∧ c.lo ≤ c.hi ∧ 11 ≤ r.lo*r.tau*c.lo ∧
    r.tau*(c.hi-c.lo)*right < 69/100 ∧ 0 < q.halfK ∧ 0 ≤ r.U-r.V ∧
    1 ≤ r.tau*c.hi*r.lo) &&
  FiniteSlab.Cert.check r.lo right r.tau (r.tau*c.hi) (rootLevel r c) (r.U-r.V)
    (rootPrimeRate r c) (rootPrimeRate r c) 1 (2*q.halfK) q.fee

theorem rootFee_checked (pe : LegendreInputs.PrimeEstimates)
    (i : S5Index) (right : ℚ) (rightEq : (s5Row i).hi = some right)
    (book : S5Cell → RootQuote) (c : S5Cell)
    (ok : finiteRootCheck (s5Row i) right c (book c) = true) :
    OnRow (s5Row i) fun n => (rootModel i book).error n c ≤
      (s5Row i).unitMass n * ((book c).fee:ℝ) := by
  classical
  intro n hn hc
  let r := s5Row i
  let q := book c
  let t := r.tau*c.hi
  let d := rootLevel r c
  let b := rootPrimeRate r c
  let V := r.cut n c.hi
  let P := axisPrimes (r.cut n c.lo) V
  obtain ⟨htest,hfee⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hlo,hle,h11,hwid,hk,hw,h1⟩ := of_decide_eq_true htest
  have top : Real.exp ((t:ℝ)*logX n) = V := (rootCut_exp r n c.hi).symm
  have hτ := Rat.cast_pos (K:=ℝ) |>.mpr (s5Frozen i).tau
  have htq : 0 ≤ t := mul_nonneg (s5Frozen i).tau.le (hlo.le.trans hle)
  have ht := Rat.cast_nonneg (K:=ℝ) |>.mpr htq
  have hv : 2 ≤ V := by
    rw [← top]
    have hlo' : (1:ℝ) ≤ (t:ℝ)*(r.lo:ℝ) := by exact_mod_cast h1
    linarith only [hlo', mul_le_mul_of_nonneg_left hc.1 ht, Real.add_one_le_exp ((t:ℝ)*logX n)]
  have vv : 0 < V := by linarith
  have card : (P.card:ℝ)/V ≤ (b:ℝ) :=
    rootPrimeRate_sound pe i c n hc hlo hle h11 P (fun _ h => h)
  have bn := (div_nonneg (Nat.cast_nonneg P.card) vv.le).trans card
  have hcap := FiniteSlab.Cert.sound hfee
  have hR : logX n ≤ (right:ℝ) := hc.2 right (by rw [rightEq]; simp)
  have budget := FiniteSlab.shellBudget n q.halfK 1 hn ⟨hc.1,hR⟩
    (Rat.cast_pos.mpr (s5Frozen i).lo) hτ hk (t:ℝ) (d:ℝ) ((r.U-r.V:ℚ):ℝ) (b:ℝ) (b:ℝ)
    (q.fee:ℝ) ht (Rat.cast_nonneg.mpr hw) bn {0} (by simp) (fun _ => P.card)
    (by simpa [top,denTop] using hv) (by simpa [top,denTop] using card)
    (by simpa [top] using (div_le_iff₀ vv).mp card) hcap
  simp only [sum_singleton,top,denTop,pow_zero,div_one] at budget
  rw [show (10331/100000:ℝ) = 0.10331 by norm_num] at budget
  have single := bandShell_one P (0.10331*Real.exp ((d:ℝ)*logX n)) V n (2*q.halfK)
    (finiteRootBand_shell i c right n hc rightEq hle hwid)
  have hw' : (r.kernel n).W = ((r.U-r.V:ℚ):ℝ) := by simp [BandRow.kernel,Greaves.W]
  have mass : r.unitMass n = 2*n/((r.tau:ℝ)*logX n) := by
    simp only [BandRow.unitMass,show r.delta=0 from (s5Frozen i).hard,Rat.cast_zero,sub_zero,one_mul]
  change (r.kernel n).W * bandShellPrice P _ V n (rootChosenK q n c) ≤ r.unitMass n*(q.fee:ℝ)
  rw [rootChosenK,if_neg (show q.halfK ≠ 0 from hk.ne'),hw',mass]
  exact (mul_le_mul_of_nonneg_left single (Rat.cast_nonneg.mpr hw)).trans budget

theorem rootError_sum (i : S5Index) (book : S5Cell → RootQuote)
    (fee : S5Cell → ℚ)
    (one : ∀ c ∈ (s5Grid i).deduct, OnRow (s5Row i) fun n =>
      (rootModel i book).error n c ≤ (s5Row i).unitMass n*(fee c:ℝ))
    (paid : ((s5Grid i).deduct.map fee).sum ≤ (s5Caps i).deductError) :
    S5RootError i (rootModel i book) := by
  intro n hn hc
  let M := (s5Row i).unitMass n
  have aux (cs : List S5Cell) (sub : ∀ c ∈ cs, c ∈ (s5Grid i).deduct) :
      (cs.map ((rootModel i book).error n)).sum ≤ M*((cs.map fee).sum:ℝ) := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons,List.sum_cons,Rat.cast_add,mul_add]
      exact add_le_add (one c (sub c (by simp)) n hn hc)
        (ih (fun d hd => sub d (List.mem_cons_of_mem _ hd)))
  exact (aux _ (fun _ h => h)).trans
    (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr paid) (s5Mass_nonneg i n hc))

end LegendreP2.Proofs.H27b
