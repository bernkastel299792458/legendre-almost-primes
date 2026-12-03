import LegendreP2.Proofs.H27a.SharpPrices
import LegendreP2.Proofs.G28.OddBlocks
import LegendreP2.Proofs.G27.TightEuler
import WideTariff
namespace K1Next.Wide.OddFees
open LegendreP2.Skeleton LegendreP2.Proofs G28 Real Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000

def factor (s c : ℚ) : ℚ :=
  if s<3 then (3*(100027/100000)/s)*(1+c) else 1+c
def query (s c : ℚ) : Prop :=
  1 ≤ s ∧ 0 ≤ c ∧ 0<G27.badExpLower (max 3 s) ∧ H27a.Price.sharpPrice .upper (max 3 s) ≤ c
instance (s c : ℚ) : Decidable (query s c) := by unfold query;infer_instance

theorem layers (s c : ℚ) (ok : query s c) (j : ℕ) :
    1+layerSum .upper (100027/100000) (s:ℝ) j  ≤  (factor s c:ℝ) := by
  obtain ⟨s1,cn,hp,hquote⟩ := ok
  have two : 2 ≤ max 3 s := (by norm_num : (2:ℚ) ≤ 3).trans (le_max_left ..)
  have cap := H27a.Price.sharpPrice_sound LegendreP2.Assembly.rosserAPI .upper (max 3 s) c two hp hquote j
  by_cases lt : s<3
  · rw [max_eq_left lt.le] at cap
    have sp : 0<(s:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℚ)<1) s1)
    have small : (s:ℝ)<3 := by exact_mod_cast lt
    unfold factor;rw [if_pos lt];push_cast
    cases j with
    | zero =>
      have v : (1:ℝ) ≤ 3*(100027/100000)/(s:ℝ) := (le_div_iff₀ sp).mpr (by linarith)
      have u : 1 ≤ (1+(c:ℝ)) := by linarith only [(Rat.cast_nonneg (K:=ℝ)).mpr cn]
      simpa [layerSum] using one_le_mul_of_one_le_of_one_le v u
    | succ j =>
      rw [upper_layer_short _ _ small j]
      have bound := mul_le_mul_of_nonneg_left (add_le_add_left cap 1) (show 0 ≤ 3*(100027/100000)/(s:ℝ) by positivity)
      push_cast at bound
      linarith only [bound]
  · rw [max_eq_right (le_of_not_gt lt)] at cap
    unfold factor;rw [if_neg lt];push_cast;linarith only [cap]

def mainPrice (lev cut c : ℚ) : ℚ := (1123/2000)/cut*factor (lev/cut) c

theorem mainRate (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (a : r.Admissible)
    (lev cut c : ℚ) (cut0 : 0<cut) (above : 28 ≤ r.tau*r.lo*cut) (ok : query (lev/cut) c) :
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
  have elog : 28 ≤ log z := by rw [logz];exact lo.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc.1 tp.le) cp.le)
  have zp : 0<z := by dsimp [z];rw [Q7.cut_eq_exp];positivity
  have large : 463181<z := (by interval_cert 40 22 : (463181:ℝ)<exp 28).trans_le ((exp_le_exp.mpr elog).trans_eq (exp_log zp))
  have ratio : log Y/log z=((lev/cut:ℚ):ℝ) := by rw [logY,logz];push_cast;field_simp
  have one : 1 ≤ log Y/log z := by rw [ratio];exact_mod_cast ok.1
  have base := oddMeanDensity_le pe LegendreP2.Assembly.rosserAPI z Y large one
  rw [ratio] at base
  have nz : 0 ≤ oddEuler z := prod_nonneg fun (p:ℕ) hp => by
    have pp : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp hp).2.2
    exact sub_nonneg.mpr ((div_le_one₀ (by linarith : (0:ℝ)<p)).mpr (by linarith))
  have sum := base.trans (mul_le_mul_of_nonneg_left (layers _ _ ok _) nz)
  have f : 0 ≤ (factor (lev/cut) c:ℝ) := by
    have h := layers (lev/cut) c ok 0
    simpa [layerSum] using (show (0:ℝ)  ≤  1+layerSum .upper (100027/100000) ((lev/cut:ℚ):ℝ) 0 by simp [layerSum]).trans h
  have eu := (G27.tightEulerBounds pe elog zp).2
  have pref : ell/2*oddEuler z  ≤  (1123/2000:ℝ)/(cut:ℝ) := by
    apply (le_div_iff₀ cp).mpr
    rw [logz] at eu
    linarith only [eu]
  change ell/2*_ ≤ _
  calc _  ≤  ell/2*(oddEuler z*(factor (lev/cut) c:ℝ)) := mul_le_mul_of_nonneg_left sum (by positivity)
       _ = (ell/2*oddEuler z)*(factor (lev/cut) c:ℝ) := by ring
       _  ≤  _ := by simpa only [mainPrice,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using mul_le_mul_of_nonneg_right pref f

def stepOK (r : BandRow) (s : AbelStep) (lev cut c : ℚ) : Prop :=
  oddCellOK r s lev cut=true ∧ min cut (lev/3) ≤ r.a ∧ 0 ≤ s.lo ∧ 0 ≤ mainPrice lev cut c ∧ oddAmplitude r s.lo*mainPrice lev cut c ≤ s.height
instance (r : BandRow) (s : AbelStep) (lev cut c : ℚ) : Decidable (stepOK r s lev cut c) := by unfold stepOK;infer_instance
theorem paidStep (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (a : r.Admissible) (deg : r.DegreeOK)
    (hard : r.delta=0) (b : BlockJob) (s : AbelStep) (lev cut c : ℚ)
    (m : b.model=.oddTree lev cut 463181) (cut0 : 0<cut) (above : 28 ≤ r.tau*r.lo*cut)
    (ok : query (lev/cut) c) (ht : stepOK r s lev cut c) : PrimeHeightJob r b s := by
  obtain ⟨sc,small,s0,j0,num⟩ := ht
  apply oddCell_price LegendreP2.Assembly.rosserAPI H25.squareAPI r b s lev cut m sc
    (fun n hn hc=>(G21.band_geometry r n hn hc a deg).1) (by rw [hard];norm_num)
  intro n hn hc q hq hlo
  let J := mainPrice lev cut c
  let ell := (r.tau:ℝ)*logX n
  let k := r.kernel n
  let C := k.W-k.w q
  let d := tagMean hybridC 463181 (r.cut n cut) (fun t=>densityMain .upper (oddPrimes (r.cut n cut)) t (r.cut n lev))
  have he : 0<ell := mul_pos (Rat.cast_pos.mpr a.2.1) ((Rat.cast_pos.mpr a.1).trans_le hc.1)
  have qr : q.Prime := (Nat.mem_primesBelow.mp hq).2
  have qpos : (0:ℝ)<q := Nat.cast_pos.mpr qr.pos
  have valid := (G21.band_geometry r n hn hc a deg).1
  have C0 : 0 ≤ C := sub_nonneg.mpr (min_le_left _ _)
  have cutoff : r.cut n (min cut (lev/3))  ≤  k.z := Real.rpow_le_rpow_of_exponent_le valid.base.le (Rat.cast_le.mpr small)
  have zm : oddRemainingMarks k q (r.cut n (min cut (lev/3)))=(fun _=>0) := funext (fun u=>oddMarks_zero k q u _ cutoff)
  have zfee : quotientTotal r n q (oddRemainingMarks k q (r.cut n (min cut (lev/3))))=0 := by simp [zm,quotientTotal,weightedTotal]
  have amp := amplitude_le r n q s valid qr.pos s0 hlo
  have main := mainRate pe r a lev cut c cut0 above ok n hn hc
  have pay : C*(ell/2*d)  ≤  (s.height:ℝ) := (mul_le_mul_of_nonneg_left main C0).trans
    ((mul_le_mul_of_nonneg_right amp (Rat.cast_nonneg.mpr j0)).trans (by exact_mod_cast num))
  change C*(((1-(r.delta:ℝ))*(2*n)/(2*(q:ℝ)))*d)+_  ≤  _
  rw [zfee,add_zero,hard,Rat.cast_zero,sub_zero,one_mul]
  unfold BandRow.unitMass
  rw [hard,Rat.cast_zero,sub_zero,one_mul]
  have v := mul_le_mul_of_nonneg_left pay (show 0 ≤ 2*(n:ℝ)/ell/q by positivity)
  change C*(2*(n:ℝ)/(2*(q:ℝ))*d) ≤ 2*(n:ℝ)/ell*(s.height:ℝ)/q
  convert v using 1 <;> field_simp [he.ne',qpos.ne'] <;> ring

#print axioms layers
#print axioms mainRate
#print axioms paidStep
end
end K1Next.Wide.OddFees


