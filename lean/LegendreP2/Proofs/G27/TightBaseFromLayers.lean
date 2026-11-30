import LegendreP2.Proofs.G27.HybridWitness
import LegendreP2.Proofs.G27.HardSupport
import LegendreP2.Proofs.G27.TightEuler

/-! S7 EXTENSION_PROOF §4, lower root on [339,340]. Reduce the entire
frozen density to a single uniform numerical Rosser layer query. -/
noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton

theorem hybridThreshold : (463181:ℝ) < Real.exp 28 := by
  calc
    (463181:ℝ) < 2^28 := by norm_num
    _ ≤ (Real.exp 1)^28 := by
      apply pow_le_pow_left₀ (by norm_num)
      linarith only [Real.add_one_le_exp 1]
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

theorem tight_cut_at (n : ℕ) (e : ℚ) :
    tightRow.cut n e = Real.exp ((13/25) * (e:ℝ) * logX n) := by
  unfold BandRow.cut BandRow.kernel
  dsimp only
  rw [← Real.exp_mul, show tightRow.tau = 13/25 by rfl]
  push_cast
  congr 1
  ring

def TightBaseLayerPrice : Prop :=
  ∀ j : ℕ, layerSum .lower (100027/100000) (3170000/577317) j ≤ 96/100000

theorem tightBase_of_layers (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (layers : TightBaseLayerPrice) : TightBaseDensity := by
  intro n hn hc
  let z := tightC n
  let Y := tightRootLevel n
  have hL : 339 ≤ logX n := by
    simpa only [show tightRow.lo = 339 by rfl, Rat.cast_ofNat] using hc.1
  have Lpos : 0 < logX n := by linarith
  have ze : z = Real.exp ((13/25)*(131/800)*logX n) := by
    simpa [z,tightC] using tight_cut_at n (131/800)
  have Ye : Y = Real.exp ((317/678)*logX n) := rfl
  have zlog : Real.log z = (13/25)*(131/800)*logX n := by rw [ze,Real.log_exp]
  have Ylog : Real.log Y = (317/678)*logX n := by rw [Ye,Real.log_exp]
  have log28 : 28 ≤ Real.log z := by rw [zlog]; linarith only [hL]
  have zpos : 0 < z := ze ▸ Real.exp_pos _
  have zz : 463181 < z := hybridThreshold.trans_le
    ((Real.exp_le_exp.mpr log28).trans_eq (Real.exp_log zpos))
  have Y100 : 100 ≤ Y := by
    rw [Ye]
    apply le_trans _ (Real.add_one_le_exp _)
    linarith only [hL]
  have hratio : Real.log Y / Real.log z = 3170000/577317 := by
    rw [Ylog,zlog]
    field_simp [ne_of_gt Lpos]
    <;> ring
  have hroot : z ≤ Real.sqrt Y := by
    apply Real.le_sqrt_of_sq_le
    rw [ze,Ye, sq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [Lpos]
  obtain ⟨t,ht,hboundary⟩ := hybridLossWitness pe rs .lower z Y zz Y100
    (fun _ => hroot) (by rw [hratio]; norm_num)
  refine ⟨t,ht,?_⟩
  have hzEuler : 0 < oddEuler z := by
    apply Finset.prod_pos
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).2.1
    have h1 : (1:ℝ) < p := by exact_mod_cast hpr.one_lt
    exact sub_pos.mpr ((one_div_lt (zero_lt_one.trans h1) zero_lt_one).mpr (by simpa using h1))
  rw [hratio] at hboundary
  have loss := hboundary.trans (mul_le_mul_of_nonneg_left (layers _) hzEuler.le)
  have hf := rs.failure .lower (oddPrimes z) t Y (fun p hp => (Finset.mem_filter.mp hp).2.1)
  change densityMain .lower (oddPrimes z) t Y = oddEuler z + (-1) * _ at hf
  have hd : oddEuler z * (1 - 96/100000) ≤ densityMain .lower (oddPrimes z) t Y := by
    linarith only [loss,hf]
  have he := (tightEulerBounds pe log28 zpos).1
  have hlog : 0 < Real.log z := by linarith
  have hfirst : (1.1228 / Real.log z) * (1-96/100000) ≤ densityMain .lower (oddPrimes z) t Y := by
    apply le_trans _ hd
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    exact (div_le_iff₀ hlog).mpr (by linarith only [he])
  let w : ℚ := tightRow.U - tightRow.V
  have hw : (tightRow.kernel n).W = (w:ℝ) := by simp [w,BandRow.kernel,Greaves.W]
  have hw0 : 0 ≤ (w:ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
  have mass : tightRow.unitMass n = 2*n/((13/25)*logX n) := by
    simp [BandRow.unitMass, show tightRow.delta=0 by rfl, show tightRow.tau=13/25 by rfl]
  have money : 2 * (131/800:ℚ) * tightMoney 3161631858214104108451511 ≤
      w * (11228/10000) * (1-96/100000) := by decide +kernel
  have cmp := Rat.cast_le (K := ℝ) |>.mpr money
  push_cast at cmp
  rw [hw,mass]
  change 2*(n:ℝ)/((13/25)*logX n) * _ ≤ (w:ℝ) * ((n:ℝ) * densityMain .lower (oddPrimes z) t Y)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hfirst (Nat.cast_nonneg n)) hw0)
  rw [zlog]
  field_simp [ne_of_gt Lpos]
  linarith only [cmp]

end LegendreP2.Proofs.G27
