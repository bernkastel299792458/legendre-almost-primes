import LegendreP2.Proofs.G27.ShellGeometric
import LegendreP2.Proofs.G27.RootShellCounts
import LegendreP2.Proofs.G27.SlabMoments

/-! S7 FOURIER_PROOF §4. The same six quantities pay every selected
q-inner prime block, with no remaining frequency or denominator sums. -/

noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

def slabPoisson (R : ℝ) (K : ℕ) := 4+3/Real.pi*(R+Real.log (34*K))

def oddSlabTerms (V a b L P X X1 : ℝ) (K : ℕ) (W0 : ℝ) : ShellTerms where
  dc := a*b*V/(K+1:ℝ)
  diagonal := 2*W0*Real.sqrt (a*a*b)*Real.sqrt V
  poisson := 2*W0*b*Real.sqrt (a*P)*V
  zero := 2*W0*(Real.sqrt (a*b*L/(2*Real.pi))*V^(3/2:ℝ)/Real.sqrt X)
  stationary := 2*W0*(4*(2/Real.pi)^(1/4:ℝ)*Real.sqrt a*b*V^(3/4:ℝ)*
    (K*X1)^(1/4:ℝ))

private theorem poisson_cap (R U V : ℝ) (n K k : ℕ) (hu : 128 ≤ U) (hv : 2 ≤ V)
    (hn : 0 < n) (hk : k ∈ Icc 1 K) (hR : logX n ≤ R) :
    4+3/Real.pi*Real.log (2+12*((k:ℝ)*((n:ℝ)^2/2+n))/(U^2*V)) ≤ slabPoisson R K := by
  obtain ⟨hk0,hkK⟩ := mem_Icc.mp hk
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk0
  have hK : 0 < (K:ℝ) := by exact_mod_cast hk0.trans hkK
  have hV : 0 < V := by linarith
  have hU : 0 < U := by linarith
  have huv : 1 ≤ U^2*V := by
    have hu1 : 1 ≤ U := by linarith
    simpa only [one_mul,one_pow] using
      mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hu1 2)
        (show (1:ℝ) ≤ V by linarith) (by norm_num) (sq_nonneg U)
  have hkn : (1:ℝ) ≤ k*n^2 := by
    simpa only [one_mul,one_pow] using
      mul_le_mul hk1 (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hn1 2)
        (by norm_num) (Nat.cast_nonneg k)
  have hkn2 : (k:ℝ)*n ≤ k*n^2 := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn1) (Nat.cast_nonneg n)]
  have hnum : 2+12*((k:ℝ)*((n:ℝ)^2/2+n))/(U^2*V) ≤ (34*K)*(n:ℝ)^2 := by
    apply (add_le_add le_rfl (div_le_self (by positivity) huv)).trans
    have hkk := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ K by exact_mod_cast hkK) (sq_nonneg (n:ℝ))
    nlinarith only [hkk,hkn,hkn2]
  have hlog := Real.log_le_log (by positivity) hnum
  rw [Real.log_mul (by positivity : (34*(K:ℝ)) ≠ 0) (by positivity)] at hlog
  change Real.log ((n:ℝ)^2) ≤ R at hR
  unfold slabPoisson
  gcongr
  linarith only [hlog,hR]

private def slabModes (U V a b L P X H : ℝ) :=
  Real.sqrt (a*a*b)*U*Real.sqrt V + b*Real.sqrt (a*P)*Real.sqrt U*V +
  Real.sqrt (a*b*L/(2*Real.pi))*(U*V)^(3/2:ℝ)/Real.sqrt X +
  4*(2/Real.pi)^(1/4:ℝ)*Real.sqrt a*b*U^(1/4:ℝ)*V^(3/4:ℝ)*H^(1/4:ℝ)

private theorem oneShell (U V b L R : ℝ) (N n m : ℕ) (hu : 128 ≤ U) (hv : 2 ≤ V)
    (hn : 0 < n) (hm : 0 < m) (hb : (N:ℝ)/V ≤ b) (hL : 1+Real.log V ≤ L)
    (hR : logX n ≤ R) :
    shellPrice U V N n (2*m) ≤
      (oddSlabTerms V (33/128) b L (slabPoisson R (2*m)) ((n:ℝ)^2/2)
        ((n:ℝ)^2/2+n) (2*m) (slabFlatCap m)).atTop U := by
  let a : ℝ := 33/128
  let al : ℝ := (oddAxis U).card/U
  let bl : ℝ := N/V
  let X : ℝ := (n:ℝ)^2/2
  let X1 : ℝ := X+n
  let K := 2*m
  let P := slabPoisson R K
  let M := slabModes U V a b L P X (K*X1)
  have hU : 0 < U := by linarith
  have hV : 0 < V := by linarith
  have ha : al ≤ a := (div_le_iff₀ hU).mpr (oddAxis_density hu)
  have ha0 : 0 ≤ al := by dsimp [al]; positivity
  have hb0 : 0 ≤ bl := by dsimp [bl]; positivity
  have ha' : 0 ≤ a := by norm_num [a]
  have hb' : 0 ≤ b := hb0.trans hb
  have L0 : 0 ≤ 1+Real.log V := by linarith [Real.log_nonneg (show 1 ≤ V by linarith)]
  have hL0 := L0.trans hL
  have hX : 0 < X := by dsimp [X]; positivity
  have hX1 : 0 < X1 := by dsimp [X1]; positivity
  have W0 : 0 ≤ slabFlatCap m := by
    have hh : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
    unfold slabFlatCap
    positivity
  have hM : 0 ≤ M := by dsimp [M,slabModes]; positivity
  have hfreq k (hk : k ∈ Icc 1 K) :
      0 ≤ oddBoxPrice U V al bl al (1+Real.log V) (k*X) (k*X1) ∧
      oddBoxPrice U V al bl al (1+Real.log V) (k*X) (k*X1) ≤ M := by
    have h1 : (1:ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
    have hlo : X ≤ k*X := by nlinarith only [mul_nonneg (sub_nonneg.mpr h1) hX.le]
    have hhi := mul_le_mul_of_nonneg_right
      (show (k:ℝ) ≤ K by exact_mod_cast (mem_Icc.mp hk).2) hX1.le
    have hP : 4+3/Real.pi*Real.log (2+12*((k:ℝ)*X1)/(U^2*V)) ≤ P :=
      poisson_cap R U V n K k hu hv hn hk hR
    have hP0 : 0 ≤ 4+3/Real.pi*Real.log (2+12*((k:ℝ)*X1)/(U^2*V)) := by
      have hh : 0 ≤ 12*((k:ℝ)*X1)/(U^2*V) := by positivity
      have hh' := Real.log_nonneg (show 1 ≤ 2+12*((k:ℝ)*X1)/(U^2*V) by linarith)
      positivity
    unfold oddBoxPrice
    dsimp only
    constructor
    · positivity
    · dsimp only [M,slabModes]
      gcongr
      all_goals first | assumption | exact Real.sqrt_le_sqrt hlo | positivity
  have hs := slabMoment_bound m
    (fun k => oddBoxPrice U V al bl al (1+Real.log V) (k*X) (k*X1)) M n ((U/2)*(V/2))
    hM hfreq
  have hd : ((oddAxis U).card:ℝ)*N/(K+1:ℝ) ≤ a*b*V/(K+1:ℝ)*U := by
    have hN := (div_le_iff₀ hV).mp hb
    have hp := mul_le_mul (oddAxis_density hu) hN (Nat.cast_nonneg N)
      (mul_nonneg ha' hU.le)
    apply (div_le_div_of_nonneg_right hp (by positivity)).trans_eq
    ring
  have hc : a*b*V/(K+1:ℝ)*U + 2*(M*slabFlatCap m) =
      (oddSlabTerms V a b L P X X1 K (slabFlatCap m)).atTop U := by
    dsimp only [M,slabModes,oddSlabTerms,ShellTerms.atTop]
    rw [Real.mul_rpow hU.le hV.le,Real.sqrt_eq_rpow U]
    ring
  unfold shellPrice
  apply max_le
  · rw [← hc]
    positivity
  · apply (add_le_add hd (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))).trans_eq hc

/-- The entire finite shell price is bounded by the same six-term expression
for every prime subset of cardinality N satisfying the supplied density b. -/
theorem treeShell_six_raw (cap V b L R : ℝ) (N n m : ℕ) (hc : 0 ≤ cap) (hv : 2 ≤ V)
    (hn : 0 < n) (hm : 0 < m) (hb : (N:ℝ)/V ≤ b) (hL : 1+Real.log V ≤ L)
    (hR : logX n ≤ R) :
    treeShellPrice cap V N n (2*m) ≤ 128*N +
      (oddSlabTerms V (33/128) b L (slabPoisson R (2*m)) ((n:ℝ)^2/2)
        ((n:ℝ)^2/2+n) (2*m) (slabFlatCap m)).bound cap := by
  have hV : 0 < V := by linarith
  have hb' : 0 ≤ b := (div_nonneg (Nat.cast_nonneg N) hV.le).trans hb
  have hW : 0 ≤ slabFlatCap m := by
    have hh : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
    unfold slabFlatCap
    positivity
  unfold treeShellPrice
  apply add_le_add le_rfl
  apply (sum_le_sum (fun j hj => oneShell (denTop cap j) V b L R N n m
    (mem_filter.mp hj).2 hv hn hm hb hL hR)).trans
  apply shellTerms_sum _ _ hc <;> dsimp only [oddSlabTerms] <;> positivity

theorem treeShell_six (cap V b L R : ℝ) (N n m : ℕ) (hc : 0 ≤ cap) (hv : 2 ≤ V)
    (hn : 0 < n) (hm : 0 < m) (hb : (N:ℝ)/V ≤ b) (hL : 1+Real.log V ≤ L)
    (hR : logX n ≤ R) :
    treeShellPrice cap V N n (2*m) ≤ 128*b*V +
      (oddSlabTerms V (33/128) b L (slabPoisson R (2*m)) ((n:ℝ)^2/2)
        ((n:ℝ)^2/2+n) (2*m) (slabFlatCap m)).bound cap := by
  apply (treeShell_six_raw cap V b L R N n m hc hv hn hm hb hL hR).trans
  apply add_le_add _ le_rfl
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ (by linarith : 0 < V)).mp hb)
    (by norm_num : (0:ℝ) ≤ 128)]

end LegendreP2.Proofs.G27
