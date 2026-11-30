import LegendreP2.Proofs.H27b.BaseData
import LegendreP2.Proofs.G27.TightBaseFromLayers
import LegendreP2.Proofs.G27.PriceQueries
import LegendreP2.Proofs.G27.BadCheck
import LegendreP2.Proofs.G26.TailPower
import LegendreP2.Proofs.G16.F2a
import LegendreP2.Proofs.G08.EulerBridge
import LegendreP2.Proofs.G03.Bridge

/-! S5 ASSEMBLY §§1–2 and §4. A tagged lower tree gives the main
term, the squarefree wheel pays its lattice difference, and T2c extends
the normalized wheel fee from the left endpoint to the entire ray. -/
noncomputable section
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27

def BaseTest (i : S5Index) : Prop :=
  let r := s5Row i
  let t := (s5Grid i).cut
  let q := baseQuote i
  let gap := 1/2-q.level
  let A := badExpLower (gap*r.lo)
  0 < t ∧ 0 < q.level ∧ 28 ≤ r.tau*t*r.lo ∧ 48 ≤ q.level*r.lo ∧
    2 ≤ q.level/(r.tau*t) ∧ 1 ≤ gap*r.lo ∧
    RosserPrice.price .lower (q.level/(r.tau*t)) ≤ q.loss ∧ q.loss ≤ 1 ∧
    0 ≤ r.U-r.V ∧ 0 < A ∧
    (r.U-r.V)*r.tau*r.lo*(4319/200000) ≤ A*q.fee ∧
    2*t*(q.height-(s5Caps i).baseError+q.fee) ≤
      (r.U-r.V)*(112288/100000)*(1-q.loss)

instance (i : S5Index) : Decidable (BaseTest i) := by unfold BaseTest; infer_instance

theorem wheel_at {z Y : ℝ} (hY : 10^12 ≤ Y) :
    roughModuliCount z (0.10331*Y) ≤ (4319/100000)*Y := by
  have h := roughModuli_wheel z (0.10331*Y) (by linarith)
  linarith only [h,hY]

theorem base_fee {L₀ τ w T fee L : ℝ} {n : ℕ}
    (hL₀ : 0 < L₀) (hτ : 0 < τ) (hW : 0 ≤ w) (hL : L₀ ≤ L)
    (hgap : 1 ≤ (1/2-T)*L₀) (hn : Real.exp (L/2) = n)
    (hpaid : w*τ*L₀*(4319/200000)*Real.exp (-((1/2-T)*L₀)) ≤ fee) :
    w*((4319/100000)*Real.exp (T*L)) ≤ 2*n/(τ*L)*fee := by
  have hLp : 0 < L := hL₀.trans_le hL
  have hd : 0 ≤ 1/2-T := by by_contra! h; nlinarith [mul_neg_of_neg_of_pos h hL₀]
  have ray := LegendreP2.Proofs.G26.tail_power (w*τ*(4319/200000)) (1/2-T) L₀ L 1
    (by positivity) hd hL₀ hL (by simpa using hgap)
  rw [pow_one,pow_one] at ray
  have heq : Real.exp (-(1/2-T)*L) = Real.exp (T*L) / n := by
    rw [← hn, ← Real.exp_sub]
    congr 1
    ring
  rw [heq] at ray
  have hscaled : (w*τ*(4319/200000)*L) * (Real.exp (T*L)/n) ≤ fee := by
    apply ray.trans
    convert hpaid using 1 <;> congr 1 <;> ring
  have hn0 : 0 < (n:ℝ) := hn ▸ Real.exp_pos _
  rw [← mul_div_assoc, div_le_iff₀ hn0] at hscaled
  rw [show 2*(n:ℝ)/(τ*L)*fee = (2*n*fee)/(τ*L) by ring, le_div_iff₀ (mul_pos hτ hLp)]
  linarith only [hscaled]

theorem base_euler (pe : LegendreInputs.PrimeEstimates) {z : ℝ} (hz : 0 < z)
    (hzlog : 28 ≤ Real.log z) : 1.12288 ≤ Real.log z * oddEuler z := by
  have hlarge := hybridThreshold.trans_le ((Real.exp_le_exp.mpr hzlog).trans_eq (Real.exp_log hz))
  have h := pe.h23 z ((Real.exp_le_exp.mpr (by linarith only [hzlog])).trans_eq (Real.exp_log hz))
  have he : |LegendreInputs.Hleft z - LegendreInputs.center z| ≤ 1/100000 := by
    apply h.trans
    rw [div_le_iff₀ (pow_pos (by linarith only [hzlog] : 0 < Real.log z) 3)]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 28) hzlog 3]
  have hprod := (Real.add_one_le_exp (-|LegendreInputs.Hleft z - LegendreInputs.center z|)).trans
    (pe.expLower z (by linarith))
  rw [LegendreP2.Proofs.G03.productNorm_eq] at hprod
  unfold LegendreP2.productNorm at hprod
  rw [LegendreP2.Proofs.G08.oddEuler_eq_two_mul_V (by linarith)]
  have hpos := mul_nonneg (by linarith : 0 ≤ Real.log z) (Primes.V_pos z).le
  nlinarith only [hprod,he,mul_le_mul_of_nonneg_right Primes.exp_euler_bounds.2 hpos]

theorem base_density_strong (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (z Y s loss : ℝ) (hz : 0 < z) (hzlog : 28 ≤ Real.log z) (hY : 100 ≤ Y)
    (hsqrt : z ≤ Real.sqrt Y) (hquot : Real.log Y / Real.log z = s) (hs : 2 ≤ s)
    (hcost : ∀ j, layerSum .lower (100027/100000) s j ≤ loss) (hloss : loss ≤ 1) :
    ∃ t, ModulusCap .lower t z Y (0.10331*Y) ∧
      1.12288*(1-loss) / Real.log z ≤ densityMain .lower (oddPrimes z) t Y := by
  have hlarge := hybridThreshold.trans_le ((Real.exp_le_exp.mpr hzlog).trans_eq (Real.exp_log hz))
  obtain ⟨t,ht,hb⟩ := hybridLossWitness pe rs .lower z Y hlarge hY (fun _ => hsqrt)
    (by rw [hquot]; simpa using hs)
  refine ⟨t,ht,?_⟩
  rw [hquot] at hb
  have hlog : 0 < Real.log z := by linarith
  have he := base_euler pe hz hzlog
  have heu : 0 < oddEuler z := pos_of_mul_pos_right (by linarith only [he] : 0 < Real.log z*oddEuler z) hlog.le
  have h := hb.trans (mul_le_mul_of_nonneg_left (hcost _) heu.le)
  have hf := rs.failure .lower (oddPrimes z) t Y (fun p hp => (Finset.mem_filter.mp hp).2.1)
  change densityMain .lower (oddPrimes z) t Y = oddEuler z + (-1) * _ at hf
  have hd : oddEuler z*(1-loss) ≤ densityMain .lower (oddPrimes z) t Y := by linarith only [h,hf]
  apply le_trans _ hd
  rw [div_le_iff₀ hlog]
  nlinarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hloss)]

theorem base_density (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (z Y s loss : ℝ) (hz : 0 < z) (hzlog : 28 ≤ Real.log z) (hY : 100 ≤ Y)
    (hsqrt : z ≤ Real.sqrt Y) (hquot : Real.log Y / Real.log z = s) (hs : 2 ≤ s)
    (hcost : ∀ j, layerSum .lower (100027/100000) s j ≤ loss) (hloss : loss ≤ 1) :
    ∃ t, ModulusCap .lower t z Y (0.10331*Y) ∧
      1.1228*(1-loss) / Real.log z ≤ densityMain .lower (oddPrimes z) t Y := by
  obtain ⟨t, hc, hd⟩ := base_density_strong pe rs z Y s loss hz hzlog hY hsqrt hquot hs hcost hloss
  exact ⟨t,hc, (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (sub_nonneg.mpr hloss)) (by linarith only [hzlog])).trans hd⟩

theorem baseTest_sound (i : S5Index) (test : BaseTest i)
    (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) : BaseClaim i := by
  intro n hn hc
  let r := s5Row i
  let q := baseQuote i
  let c := (s5Grid i).cut
  let s := q.level/(r.tau*c)
  let L := logX n
  let z := r.cut n c
  let Y := Real.exp ((q.level:ℝ)*L)
  let w := r.U-r.V
  let gap := 1/2-q.level
  let A := badExpLower (gap*r.lo)
  change 0 < c ∧ 0 < q.level ∧ 28 ≤ r.tau*c*r.lo ∧ 48 ≤ q.level*r.lo ∧
    2 ≤ s ∧ 1 ≤ gap*r.lo ∧ RosserPrice.price .lower s ≤ q.loss ∧ q.loss ≤ 1 ∧
    0 ≤ w ∧ 0 < A ∧ w*r.tau*r.lo*(4319/200000) ≤ A*q.fee ∧
    2*c*(q.height-(s5Caps i).baseError+q.fee) ≤ w*(112288/100000)*(1-q.loss) at test
  obtain ⟨hcpos,hT,hlz,hly,hs,hgap,hcharge,hloss,hw,hA,hfee,hpay⟩ := test
  have hL : (r.lo:ℝ) ≤ L := hc.1
  have hτ : 0 < (r.tau:ℝ) := Rat.cast_pos.mpr (s5Frozen i).tau
  have hlo : 0 < (r.lo:ℝ) := Rat.cast_pos.mpr (s5Frozen i).lo
  have hLp : 0 < L := hlo.trans_le hL
  have hcp : 0 < (c:ℝ) := Rat.cast_pos.mpr hcpos
  have hTp : 0 < (q.level:ℝ) := Rat.cast_pos.mpr hT
  have hW : 0 ≤ (w:ℝ) := Rat.cast_nonneg.mpr hw
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hnExp : Real.exp (L/2) = n := by
    dsimp [L, logX]
    rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
      Real.exp_log hn0]
  have delta : r.delta = 0 := (s5Frozen i).hard
  have mass : r.unitMass n = 2*n/((r.tau:ℝ)*L) := by simp [BandRow.unitMass, delta, L]
  have unitW : (r.kernel n).W = (w:ℝ) := by simp [w,BandRow.kernel,Greaves.W]
  have ze : z = Real.exp ((r.tau:ℝ)*c*L) := by
    dsimp [z,BandRow.cut,BandRow.kernel,L]
    rw [← Real.exp_mul]
    congr 1
    ring
  have zz : 0 < z := ze ▸ Real.exp_pos _
  have zlog : Real.log z = (r.tau:ℝ)*c*L := by rw [ze, Real.log_exp]
  have Ylog : Real.log Y = (q.level:ℝ)*L := Real.log_exp _
  have log28 : 28 ≤ Real.log z := by
    rw [zlog]
    apply le_trans _ (mul_le_mul_of_nonneg_left hL (mul_pos hτ hcp).le)
    exact_mod_cast hlz
  have log48 : 48 ≤ (q.level:ℝ)*L := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hL hTp.le)
    exact_mod_cast hly
  have Ybig : 10^12 ≤ Y := calc
    (10:ℝ)^12 ≤ 2^48 := by norm_num
    _ ≤ (Real.exp 1)^48 := pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _
    _ = Real.exp 48 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ Y := Real.exp_le_exp.mpr log48
  have hs' : 2 ≤ (s:ℝ) := by exact_mod_cast hs
  have sCast : (s:ℝ) = (q.level:ℝ)/((r.tau:ℝ)*c) := by simp [s]
  have hsqrt : z ≤ Real.sqrt Y := by
    apply Real.le_sqrt_of_sq_le
    rw [ze, sq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [sCast, le_div_iff₀ (mul_pos hτ hcp)] at hs'
    nlinarith only [mul_le_mul_of_nonneg_right hs' hLp.le]
  obtain ⟨tags,hcap,hd⟩  := base_density_strong pe rs z Y s q.loss zz log28 (by linarith only [Ybig])
    hsqrt (by rw [zlog,Ylog,sCast]; field_simp) hs'
    (RosserPrice.price_sound rs .lower s q.loss hs hcharge) (by exact_mod_cast hloss)
  have feeReal : (w:ℝ)*((4319/100000)*Y) ≤ r.unitMass n * (q.fee:ℝ) := by
    rw [mass]
    refine base_fee hlo hτ hW hL ?_ hnExp ?_
    · simpa only [gap, Rat.cast_one, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, Rat.cast_mul] using (Rat.cast_le (K:=ℝ)).mpr hgap
    · have hE := badExpLower_sound (gap*r.lo)
      change (A:ℝ) ≤ _ at hE
      have hA' := Rat.cast_pos (K:=ℝ) |>.mpr hA
      have heq : (((gap*r.lo:ℚ):ℝ)) = (1/2-(q.level:ℝ))*(r.lo:ℝ) := by simp [gap]
      rw [heq] at hE
      have hf' : (w:ℝ)*r.tau*r.lo*(4319/200000) ≤ (A:ℝ)*q.fee := by simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using Rat.cast_le (K:=ℝ) |>.mpr hfee
      have hf0 : 0 ≤ (q.fee:ℝ) := by
        have : 0 ≤ (A:ℝ)*q.fee := (by positivity : 0 ≤ (w:ℝ)*r.tau*r.lo*(4319/200000)).trans hf'
        exact nonneg_of_mul_nonneg_right this hA'
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      exact hf'.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hE hf0)
  have mainReal : r.unitMass n * ((q.height:ℝ)-(s5Caps i).baseError+q.fee) ≤
      (w:ℝ)*((n:ℝ)*densityMain .lower (oddPrimes z) tags Y) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn0.le) hW)
    have h := Rat.cast_le (K:=ℝ) |>.mpr hpay
    push_cast at h
    rw [mass, zlog]
    field_simp [hτ.ne', hcp.ne', hLp.ne']
    linarith only [h]
  have hlg := hybridThreshold.trans_le ((Real.exp_le_exp.mpr log28).trans_eq (Real.exp_log zz))
  have hb2 : 2 < z := by linarith only [hlg]
  have hS := (quotientTree_bounds rs n 0 1 z tags Y hb2).1
  rw [quotientTree_expansion LegendreP2.Proofs.G16.residue_mass .lower _ _ _ _ _ _ hn
    (by decide) (by norm_num)] at hS
  norm_num only [sub_zero, one_mul, Nat.cast_one, mul_one,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hS
  have herr := treeLatticeError_hard .lower n 1 z tags Y (0.10331*Y) hn (by decide)
      (by dsimp [Y]; positivity) hcap
  have he := (mul_le_mul_of_nonneg_left (herr.trans (wheel_at Ybig)) hW).trans feeReal
  have rootEq : rootPrefix r n c = (w:ℝ)*quotientSift n 0 1 z := by
    simp only [rootPrefix, quotientSift, delta, Rat.cast_zero, weightedTotal, one_dvd, if_true,
      Nat.div_one, ← unitW, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    change _ * (_ * siftIndicator m z) = _ * (_ * siftIndicator m z)
    ring
  change r.unitMass n * (q.height:ℝ) - r.unitMass n * (s5Caps i).baseError ≤ rootPrefix r n c
  rw [rootEq]
  linarith only [mainReal, mul_le_mul_of_nonneg_left hS hW, he,
    mul_le_mul_of_nonneg_left (neg_abs_le (treeLatticeError .lower n 0 1 z tags Y)) hW]

end LegendreP2.Proofs.H27b
