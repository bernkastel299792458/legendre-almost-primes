import S8.RealRows.LocalHeight
import SmoothPrices.Envelope
import OddPricing
import LegendreP2.Proofs.H27a.Euler
namespace PrimeAlternative.SmoothSquares.Sharp32.Odd
open K1Next.SmoothPrices LegendreP2.Skeleton LegendreP2.Proofs G28 Real Finset K1Next.Wide.OddFees
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem mainRate (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (a : r.Admissible)
    (lev cut c : ℚ) (cut0 : 0<cut) (above : 13049/1000 ≤ r.tau*r.lo*cut) (ok : query (lev/cut) c) :
    OddMainRate r lev cut (K1Next.SmoothPrices.Odd.mainPrice lev cut c) := by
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
  have elog : (13049/1000:ℝ) ≤ log z := by rw [logz];exact lo.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc.1 tp.le) cp.le)
  have zp : 0<z := by dsimp [z];rw [Q7.cut_eq_exp];positivity
  have large : 463181<z := (by interval_cert 40 22 : (463181:ℝ)<exp (13049/1000)).trans_le ((exp_le_exp.mpr elog).trans_eq (exp_log zp))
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
  have eu0 := (H27a.eulerBounds pe (t:=13049/1000) (by norm_num) (by decide +kernel) zp (by norm_num at elog ⊢;exact elog)).2
  have quote : H27a.eulerHi (13049/1000) ≤ 11235/10000 := by decide +kernel
  have eu : log z*oddEuler z ≤ (11235/10000:ℝ) := eu0.trans (by simpa using (Rat.cast_le (K:=ℝ)).mpr quote)
  have pref : ell/2*oddEuler z  ≤  (11235/20000:ℝ)/(cut:ℝ) := by
    apply (le_div_iff₀ cp).mpr
    rw [logz] at eu
    linarith only [eu]
  change ell/2*_ ≤ _
  calc _  ≤  ell/2*(oddEuler z*(K1Next.Wide.OddFees.factor (lev/cut) c:ℝ)) := mul_le_mul_of_nonneg_left sum (by positivity)
       _ = (ell/2*oddEuler z)*(K1Next.Wide.OddFees.factor (lev/cut) c:ℝ) := by ring
       _  ≤  _ := by simpa only [K1Next.SmoothPrices.Odd.mainPrice,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using mul_le_mul_of_nonneg_right pref f

#print axioms mainRate
end
end PrimeAlternative.SmoothSquares.Sharp32.Odd

namespace PrimeAlternative.SmoothSquares.Sharp32.Height
open K1Next.SmoothPrices ClosedCusp.LocalHeight LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 Q7 Real Finset
noncomputable section
set_option maxHeartbeats 0
theorem oddMainBill (pe : LegendreInputs.PrimeEstimates) {r : BandRow} {hi : ℚ}
    (row : rowOK r hi) (a : r.Admissible) (v : OnRow r fun n=>(r.kernel n).Valid)
    (s : AbelStep) (lev cut c m : ℚ) (cut0 : 0<cut) (large : 13049/1000 ≤ r.tau*r.lo*cut)
    (quote : K1Next.Wide.OddFees.query (lev/cut) c) (s0 : 0 ≤ s.lo)
    (nonneg : 0 ≤ K1Next.SmoothPrices.Odd.mainPrice lev cut c) (budget : oddAmplitude r s.lo*K1Next.SmoothPrices.Odd.mainPrice lev cut c ≤ m) :
    OddMainBill r s lev cut m := by
  intro n hn hc q hq lo
  let D := tagMean hybridC 463181 (r.cut n cut) (fun t=>densityMain .upper (oddPrimes (r.cut n cut)) t (r.cut n lev))
  have density := PrimeAlternative.SmoothSquares.Sharp32.Odd.mainRate pe r a lev cut c cut0 large quote n hn hc
  have rate : ((r.tau:ℝ)*logX n)*(D/2) ≤ K1Next.SmoothPrices.Odd.mainPrice lev cut c := by
    change ((r.tau:ℝ)*logX n)/2*D ≤ _ at density
    linarith only [density]
  have h := normalized (C:=(r.kernel n).W-(r.kernel n).w q) (m:=m) (q:=q) (facts row hn hc) (sub_nonneg.mpr (min_le_left _ _))
    (amplitude_le r n q s (v n hn hc) (G22.mem_primesLT_iff.mp hq).1.pos s0 lo)
    (Rat.cast_nonneg.mpr nonneg) rate (by exact_mod_cast budget)
  change ((r.kernel n).W-(r.kernel n).w q)*(((1-(r.delta:ℝ))*(2*n)/(2*(q:ℝ)))*D) ≤ _
  convert h using 1 <;> ring

theorem odd (pe : LegendreInputs.PrimeEstimates) {r : BandRow} {h : ℚ} (x : ClosedCusp.LocalHeight.Context r h)
    (j : BlockJob) (B : PairBlock) (lev cut c : ℚ) (check : B.check r h=true)
    (kind : B.kind=.odd) (endp : B.cut=min cut (lev/3)) (model : j.model=.oddTree lev cut 463181)
    (quote : K1Next.Wide.OddFees.query (lev/cut) c) (cut0 : 0<cut) (large : 13049/1000≤r.tau*r.lo*cut)
    (nonneg : 0≤K1Next.SmoothPrices.Odd.mainPrice lev cut c) (steps : OddSteps r j B lev cut c=true) :
    ∀ s∈j.block.steps, PrimeHeightJob r j s := by
  intro s hs
  obtain ⟨geo,bill⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp steps s hs)
  obtain ⟨a,b,s0,pay⟩ := of_decide_eq_true bill
  apply oddCell_price LegendreP2.Assembly.rosserAPI H25.squareAPI r j s lev cut model geo x.geometry x.delta
  apply oddTariff_of_pairs pe check kind lev cut endp s (s.height-B.claim) ⟨a,b⟩
  · exact oddMainBill pe x.row x.adm x.geometry s lev cut c _ cut0 large quote s0 nonneg (by linarith only [pay])
  · linarith

theorem freeOdd (pe : LegendreInputs.PrimeEstimates) {r : BandRow} {h : ℚ} (x : ClosedCusp.LocalHeight.Context r h)
    (j : BlockJob) (lev cut c : ℚ) (small : min cut (lev/3)≤r.a) (model : j.model=.oddTree lev cut 463181)
    (quote : K1Next.Wide.OddFees.query (lev/cut) c) (cut0 : 0<cut) (large : 13049/1000≤r.tau*r.lo*cut)
    (nonneg : 0≤K1Next.SmoothPrices.Odd.mainPrice lev cut c) (steps : j.block.steps.all (fun s=>oddCellOK r s lev cut && decide
      (0 ≤ s.lo ∧ oddAmplitude r s.lo*K1Next.SmoothPrices.Odd.mainPrice lev cut c ≤ s.height))=true) :
    ∀ s∈j.block.steps, PrimeHeightJob r j s := by
  intro s hs
  obtain ⟨geo,bill⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp steps s hs)
  obtain ⟨s0,pay⟩ := of_decide_eq_true bill
  exact oddCell_price LegendreP2.Assembly.rosserAPI H25.squareAPI r j s lev cut model geo x.geometry x.delta
    (oddNoPair s lev cut x.geometry small (oddMainBill pe x.row x.adm x.geometry s lev cut c _
      cut0 large quote s0 nonneg pay))


#print axioms odd
#print axioms freeOdd
end
end PrimeAlternative.SmoothSquares.Sharp32.Height
