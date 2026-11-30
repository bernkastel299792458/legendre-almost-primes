import LegendreP2.Assembly.AnalyticSingleton
import LegendreP2.Proofs.G01.N1
import LegendreP2.Proofs.G02.Prefix
import LegendreP2.Proofs.G03.All
import LegendreP2.Proofs.G06.W0
import LegendreP2.Proofs.G06.W1
import LegendreP2.Proofs.G07.SieveSquare
import LegendreP2.Proofs.G07.SieveWeight
import LegendreP2.Proofs.G08.P4a
import LegendreP2.Proofs.G08.P4b
import LegendreP2.Proofs.G09.FirstFailure
import LegendreP2.Proofs.G09.Pointwise
import LegendreP2.Proofs.G10.AveragedBoundary
import LegendreP2.Proofs.G11.EnvelopeTail
import LegendreP2.Proofs.G11.SmoothSupportCount
import LegendreP2.Proofs.G11.TagSupport
import LegendreP2.Proofs.G13.FullGram
import LegendreP2.Proofs.G13.G2b
import LegendreP2.Proofs.G14.GcdSeparate
import LegendreP2.Proofs.G14.LcmBox
import LegendreP2.Proofs.G14.LcmGroup
import LegendreP2.Proofs.G15.Moments
import LegendreP2.Proofs.G16.F2a
import LegendreP2.Proofs.G16.F2b
import LegendreP2.Proofs.G16.F2c
import LegendreP2.Proofs.G17.B1
import LegendreP2.Proofs.G18.B2Full
import LegendreP2.Proofs.G18.B3a
import LegendreP2.Proofs.G18.B4b
import LegendreP2.Proofs.G19.Spacing
import LegendreP2.Proofs.G19.Weighted
import LegendreP2.Proofs.G20.HardFourier
import LegendreP2.Proofs.G20.OriginalHard
import LegendreP2.Proofs.G20.SmoothFourier
import LegendreP2.Proofs.G21.Band
import LegendreP2.Proofs.G22.T1a
import LegendreP2.Proofs.G22.T1b
import LegendreP2.Proofs.G22.T2b
import LegendreP2.Proofs.G22.U2k
import LegendreP2.Proofs.G24.WheelLP
import LegendreP2.Proofs.G24.WheelMask

/-! S1 WEIGHTS §§1–4, S5 ASSEMBLY §§1–4 and S9 PROOF §1.
Assemble the sieve and Fourier estimates, extract a witness from a positive
window score, and sum the signed outer charges. All statements refer to the
same kernels, windows and receipts as the numerical row tables. -/
namespace LegendreP2.Assembly
open Skeleton Proofs Finset

theorem derive (h : LegendreInputs.Dusart56) : LegendreInputs.PrimeEstimates :=
  G03.derive h

theorem rosserAPI : RosserAPI :=
  ⟨G08.hybrid_record, G08.hybrid_ratio, G09.rosser_pointwise, G09.first_failure,
    G10.averaged_boundary, G11.envelope_tail, G11.tag_support, G11.smooth_support_count⟩

theorem selbergAPI : SelbergAPI :=
  ⟨G12.optimal_square, G13.full_gram, G13.restricted_gram, Assembly.joint_singleton,
    G14.lcm_group, G14.gcd_separate, G14.lcm_box_L2, G15.signed_moments,
    G16.lattice_smooth, G16.phase_block, G16.residue_mass, G07.bad_square_bound⟩

theorem fourierAPI : FourierAPI :=
  ⟨G19.weightedSingle_bound G19.spacing_bound,
    G18.oddSingle_bound G18.oddPoisson_bound G18.oddStationary_bound,
    G20.hardFourier_bound G17.vaalerBound, G20.originalHard_bound G17.vaalerBound,
    G20.smoothFourier_bound⟩

theorem wheelAPI : WheelAPI := ⟨G24.wheelLP_bound G24.wheelMask_bound⟩

theorem lower_le_corrected (k : Greaves) (hk : k.Valid) (m : ℕ) (hm : 0 < m) :
    lowerWeight k m ≤ correctedWeight k m := by
  rw [G07.buchstab_diagonal k hk m hm]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro p hp
  have hcut := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
  apply mul_nonneg (G06.greaves_nonneg k hk p hcut)
  unfold siftIndicator
  split <;> norm_num

theorem witness_of_score (n : ℕ) (δ : ℝ) (k : Greaves) (hk : k.Valid)
    (hend : ((n^2 + 2*n : ℕ) : ℝ) < k.D ^ k.g) (hscore : 0 < windowScore n δ k) :
    Good n := by
  classical
  rw [Skeleton.score_eq_sum] at hscore
  by_contra h
  apply (not_le_of_gt hscore)
  apply Finset.sum_nonpos
  intro m hm
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hm
  have hpos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hlo
  have he := (Skeleton.window_end n m).mp hhi
  have hno : ¬ ArithmeticFunction.cardFactors m ≤ 2 := fun hc => h ⟨m, hlo, hhi, hc⟩
  have hbound := G06.greaves_pointwise k hk m hpos ((Nat.cast_le.mpr he).trans_lt hend)
  simp [hno] at hbound
  apply mul_nonpos_of_nonneg_of_nonpos _ ((Assembly.lower_le_corrected k hk m hpos).trans hbound)
  simp only [windowWeight, ite_eq_left hm]
  split <;> positivity

theorem degreeOK_of_test (r : BandRow) (terms : ℕ) (h : r.DegreeTest terms) : r.DegreeOK := by
  obtain ⟨he, hl, ht⟩ := h
  have hE := G01.expLowerSum_sound (r.lo/2) terms (by positivity)
  have hT : (2 : ℝ) < (r.eps : ℝ) * r.lo * (expLowerSum (r.lo/2) terms : ℝ) :=
    by exact_mod_cast ht
  push_cast at hE
  have hP : (0 : ℝ) ≤ (r.eps : ℝ) * r.lo := by positivity
  unfold BandRow.DegreeOK
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_lt_iff₀ (Real.exp_pos _)).mpr (hT.trans_le (mul_le_mul_of_nonneg_left hE hP))

theorem bandWitness (r : BandRow) (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n))
    (ha : r.Admissible) (hd : r.DegreeOK) (hb : r.Bounds n) : Good n := by
  obtain ⟨hk, he, hm⟩ := G21.band_geometry r n hn hc ha hd
  have hgc : (r.cost : ℝ) < (r.grant : ℝ) := by
    exact_mod_cast ha.2.2.2.2.2.2.2.2.2.2.2.2.2
  apply Assembly.witness_of_score n r.delta (r.kernel n) hk he
  unfold windowScore
  linarith [hb.positive, hb.negative, mul_lt_mul_of_pos_left hgc hm]

theorem negativeReceiptBound (p : NegativeReceipt) (r : BandRow) (n : ℕ)
    (hc : p.check r = true) (hk : p.Knots r n) (hb : ∀ s ∈ p.blocks, s.Sound r n)
    (hbase : 1 < (r.kernel n).D) (hm : 0 ≤ r.unitMass n) :
    negativeTotal n r.delta (r.kernel n) ≤ r.unitMass n * r.cost := by
  simp only [NegativeReceipt.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  have tab := G22.freezeAbel p r n hbase hc.1 hc.2.1 hk
  have hd : (p.amount : ℝ) ≤ (r.cost : ℝ) := by exact_mod_cast hc.2.2
  apply (G22.combineOuter p r n hbase hc.1 hb).trans
  apply mul_le_mul_of_nonneg_left _ hm
  rw [NegativeReceipt.amount, Rat.cast_add] at hd
  linarith only [tab, hd]

theorem upperNegativeReceipts (h : LegendreInputs.PrimeEstimates) (r : BandRow) (hr : r.Admissible)
    (p : OuterPlan) (reg : NegativeRegistration r p)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) (hd : 1 < (r.kernel n).D)
    (hm : 0 ≤ r.unitMass n) : negativeTotal n r.delta (r.kernel n) ≤ r.unitMass n * r.cost := by
  have hall := reg.check
  simp only [OuterPlan.check, Bool.and_eq_true] at hall
  apply negativeReceiptBound p.receipt r n hall.1.1 (G22.highKnotSound h r hr p hall.2 n hn hc) _ hd hm
  intro b hb
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
  have hf := List.all_eq_true.mp hall.1.2 j hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  apply G22.block_of_signed r n j.block j.model hd hf.1.2
    (fun s hs => reg.price j hj s hs n hn hc)
  by_cases hm' : j.model = .pointwise
  · rw [hm']
    exact Skeleton.pointwiseOsc r n j.block hm hf.2
  · exact reg.osc j hj hm' n hn hc

/-- The two original finite-prefix assembly statements are available at the old cutoff. -/
theorem prefixWitness (n : ℕ) (hn : 1 ≤ n) (hs : n < 11790) : Good n := by
  obtain ⟨ws, _, h⟩ := G02.directPrefixData
  let i : Fin 11789 := ⟨n - 1, by omega⟩
  have hi : i.val + 1 = n := by dsimp [i]; omega
  simpa only [hi] using Skeleton.directCheck_sound (h i)

theorem seam_lower (n : ℕ) (hn : 11790 ≤ n) : 75/4 ≤ logX n := by
  refine G03.seam_bounds.2.trans (Real.log_le_log (by positivity) ?_)
  gcongr

end LegendreP2.Assembly
