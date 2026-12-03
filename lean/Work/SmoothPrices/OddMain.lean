import SmoothPrices.Envelope
import OddPricing
import LegendreP2.Proofs.H27a.Euler
namespace K1Next.SmoothPrices.Odd
open LegendreP2.Skeleton LegendreP2.Proofs G28 Real Finset K1Next.Wide.OddFees
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def mainPrice (lev cut c : ℚ) : ℚ := (11235/20000)/cut*K1Next.Wide.OddFees.factor (lev/cut) c

theorem mainRate (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (a : r.Admissible)
    (lev cut c : ℚ) (cut0 : 0<cut) (above : 261/20 ≤ r.tau*r.lo*cut) (ok : query (lev/cut) c) :
    OddMainRate r lev cut (mainPrice lev cut c) := by
  intro n hn hc
  let ell := (r.tau:ℝ)*logX n
  let z := r.cut n cut
  let Y := r.cut n lev
  have tp := (Rat.cast_pos (K:=ℝ)).mpr a.2.1
  have ep : 0<ell := mul_pos tp ((Rat.cast_pos.mpr a.1).trans_le hc.1)
  have cp := (Rat.cast_pos (K:=ℝ)).mpr cut0
  have logz : log z=ell*(cut:ℝ) := by dsimp [z];rw [Q7.cut_eq_exp,log_exp]
  have logY : log Y=ell*(lev:ℝ) := by dsimp [Y];rw [Q7.cut_eq_exp,log_exp]
  have lo := (Rat.cast_le (K:=ℝ)).mpr above
  push_cast at lo
  have elog : (261/20:ℝ) ≤ log z := by rw [logz];exact lo.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc.1 tp.le) cp.le)
  have zp : 0<z := by dsimp [z];rw [Q7.cut_eq_exp];positivity
  have large : 463181<z := (by interval_cert 40 22 : (463181:ℝ)<exp (261/20)).trans_le ((exp_le_exp.mpr elog).trans_eq (exp_log zp))
  have ratio : log Y/log z=((lev/cut:ℚ):ℝ) := by rw [logY,logz];push_cast;field_simp
  have one : 1 ≤ log Y/log z := by rw [ratio];exact_mod_cast ok.1
  have base := oddMeanDensity_le pe LegendreP2.Assembly.rosserAPI z Y large one
  rw [ratio] at base
  have nz : 0 ≤ oddEuler z := prod_nonneg fun (p:ℕ) hp => by
    have pp : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp hp).2.2
    exact sub_nonneg.mpr ((div_le_one₀ (by linarith : (0:ℝ)<p)).mpr (by linarith))
  have sum := base.trans (mul_le_mul_of_nonneg_left (layers _ _ ok _) nz)
  have f : 0 ≤ (K1Next.Wide.OddFees.factor (lev/cut) c:ℝ) := by
    have h := layers (lev/cut) c ok 0
    simpa [layerSum] using (show (0:ℝ)  ≤  1+layerSum .upper (100027/100000) ((lev/cut:ℚ):ℝ) 0 by simp [layerSum]).trans h
  have eu0 := (H27a.eulerBounds pe (t:=261/20) (by norm_num) (by decide +kernel) zp (by norm_num at elog ⊢;exact elog)).2
  have quote : H27a.eulerHi (261/20) ≤ 11235/10000 := by decide +kernel
  have eu : log z*oddEuler z ≤ (11235/10000:ℝ) := eu0.trans (by simpa using (Rat.cast_le (K:=ℝ)).mpr quote)
  have pref : ell/2*oddEuler z  ≤  (11235/20000:ℝ)/(cut:ℝ) := by
    apply (le_div_iff₀ cp).mpr
    rw [logz] at eu
    linarith only [eu]
  change ell/2*_ ≤ _
  calc _  ≤  ell/2*(oddEuler z*(K1Next.Wide.OddFees.factor (lev/cut) c:ℝ)) := mul_le_mul_of_nonneg_left sum (by positivity)
       _ = (ell/2*oddEuler z)*(K1Next.Wide.OddFees.factor (lev/cut) c:ℝ) := by ring
       _  ≤  _ := by simpa only [mainPrice,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using mul_le_mul_of_nonneg_right pref f

#print axioms mainRate
end
end K1Next.SmoothPrices.Odd
