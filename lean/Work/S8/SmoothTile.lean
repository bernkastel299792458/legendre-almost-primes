import S8.SmoothReflection
import LegendreP2.Proofs.H28.FreqRowChecker
import LegendreP2.Proofs.H28.FreqCover

namespace LegendreP2.Proofs.S8SmoothMoments
open Real Q6 G28 H28 Finset LegendreP2.Skeleton LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 0

def geometry (D : OddIntervalData) (r : BandRow) (job : BlockJob) (lev cut : ℚ) : Bool := decide
  (job.model=.oddTree lev cut 463181 ∧ r.tau=D.tau ∧ 1/10≤r.delta ∧ r.delta≤1/2 ∧
   job.block.lo=D.qlo ∧ job.block.hi=D.qhi ∧ lev=D.level ∧ oddAmplitude r job.block.lo=D.amplitude ∧
   0<D.loL ∧ 0<D.tau ∧ 0<D.qlo ∧ D.qlo≤D.qhi ∧ 0<D.amplitude ∧
   D.tau*D.hiL*(D.qhi-D.qlo)<(69/100)*D.depth ∧ 23≤D.tau*D.loL*D.qlo-7/10 ∧
   0≤lev ∧ 10≤D.tau*D.loL*lev ∧ 1+D.tau*D.hiL*D.qhi≤D.hiL ∧
   1+D.tau*D.hiL*lev≤D.hiL ∧ 23≤D.hiL)

theorem paid_at (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (r : BandRow) (adm : r.Admissible) (degree : r.DegreeOK) (job : BlockJob) (lev cut : ℚ)
    (D : OddIntervalData) (outer : Bool) (bits : ℕ) (frame : geometry D r job lev cut=true)
    (density : checkDensity D=true) (pay : receipt bits D outer r.delta job.block.oscillation=true)
    (n : ℕ) (hn : 1≤n) (hc : r.Contains (logX n)) (lo : (D.loL:ℝ)≤logX n) (hi : logX n≤(D.hiL:ℝ)) :
    job.model.paysOscillation r n job.block := by
  obtain ⟨model,rt,δ0,δh,jlo,jhi,levEq,ampEq,lo0,tau0,qlo0,order,amp0,width,
    tier,lev0,ten,qLength,dLength,cap⟩ := of_decide_eq_true frame
  let t := logX n
  change (D.loL:ℝ) ≤ t at lo
  change t ≤ (D.hiL:ℝ) at hi
  let ell := (D.tau:ℝ)*t
  let y := (D.tau:ℝ)*D.loL*D.qlo
  let Q := blockPrimes r n job.block
  let w := fun q => (r.kernel n).W-(r.kernel n).w q
  let z := r.cut n cut
  let Y := r.cut n lev
  let α := (D.amplitude:ℝ)
  let den := oddPrimeDensity (ell*D.qlo) (ell*D.qhi) (y-7/10) y
  have tp := (Rat.cast_pos.mpr lo0).trans_le lo
  have taup := (Rat.cast_pos (K:=ℝ)).mpr tau0
  have ep : 0 < ell := mul_pos taup tp
  have qs := (Rat.cast_pos (K:=ℝ)).mpr qlo0
  have ord := (Rat.cast_le (K:=ℝ)).mpr order
  have lp := (Rat.cast_nonneg (K:=ℝ)).mpr lev0
  have ap : 0 < α := Rat.cast_pos.mpr amp0
  have cutEq (c : ℚ) : r.cut n c = Real.exp (ell*c) := by
    change Real.exp ((r.tau:ℝ)*t) ^ (c:ℝ) = _
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,rt]
  have bounds (q : ℕ) (hq : q ∈ Q) :
      q.Prime ∧ Real.exp (ell*D.qlo) ≤ q ∧ (q:ℝ) < Real.exp (ell*D.qhi) := by
    obtain ⟨m,h⟩ := mem_filter.mp hq
    rw [← jlo,← cutEq,← jhi,← cutEq]
    exact ⟨(Nat.mem_primesBelow.mp m).2,h,Nat.lt_ceil.mp (Nat.mem_primesBelow.mp m).1⟩
  have hk := (G21.band_geometry _ n hn hc adm degree).1
  have aw (q : ℕ) (hq : q ∈ Q) : |w q| ≤ α := by
    obtain ⟨m,h⟩ := mem_filter.mp hq
    change |(r.kernel n).W - (r.kernel n).w q| ≤ (D.amplitude:ℝ)
    rw [← ampEq,abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    exact amplitude_le r n q ⟨job.block.lo,job.block.hi,0,0,0⟩ hk
      (Nat.mem_primesBelow.mp m).2.pos (by simpa only [jlo] using qlo0.le) h
  have sL : 23 ≤ y-7/10 := by
    simpa only [y,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr tier
  have y0 : y ≤ ell*D.qlo := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left lo taup.le) qs.le
  have ten' : (10:ℝ) ≤ (D.tau:ℝ)*D.loL*lev := by
    simpa only [Rat.cast_mul,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr ten
  have big : 1000 ≤ Y := (by interval_cert 24 8 : (1000:ℝ) < Real.exp 10).le.trans
    ((Real.exp_le_exp.mpr (ten'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left lo taup.le) lp))).trans_eq (cutEq lev).symm)
  have qL : (1:ℝ)+(D.tau:ℝ)*D.hiL*D.qhi ≤ D.hiL := by
    simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr qLength
  have dL : (1:ℝ)+(D.tau:ℝ)*D.hiL*lev ≤ D.hiL := by
    simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr dLength
  have nearQ : 1+ell*D.qhi ≤ D.hiL := by
    dsimp only [ell]
    linarith only [qL,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi taup.le) (qs.le.trans ord)]
  have nearD : 1+Real.log (0.10331*Y) ≤ D.hiL := by
    dsimp only [Y]
    rw [cutEq,Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
    dsimp only [ell]
    have neg := Real.log_nonpos (by norm_num : (0:ℝ) ≤ 0.10331) (by norm_num)
    linarith only [neg,dL,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi taup.le) lp]
  have ratio := Real.log_nonneg ((one_le_div (mul_pos ep qs)).mpr (mul_le_mul_of_nonneg_left ord ep.le))
  have den0 : 0 ≤ den := by
    change 0 ≤ min _ (min _ _)
    have yp : 0 < y := by linarith only [sL]
    have sp : 0 < y-7/10 := by linarith only [sL]
    exact le_min (by norm_num) (le_min (by positivity) (by positivity))
  have xEq : (n:ℝ)^2 = Real.exp t := (Real.exp_log (pow_pos (Nat.cast_pos.mpr hn) 2)).symm
  have nEq : (n:ℝ) = Real.exp (t/2) := by
    dsimp [t,logX]
    rw [Real.log_pow,Nat.cast_ofNat,show (2:ℝ)*Real.log n/2 = Real.log n by ring,
      Real.exp_log (Nat.cast_pos.mpr hn)]
  have wth : (D.tau:ℝ)*D.hiL*(D.qhi-D.qlo) < (69/100)*(D.depth:ℝ) := by
    simpa only [Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using
      (Rat.cast_lt (K:=ℝ)).mpr width
  have dep : Real.exp (ell*D.qhi) < Real.exp (ell*D.qlo) * (2:ℝ)^D.depth := by
    have lg : (69/100:ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have grow := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi taup.le) (sub_nonneg.mpr ord)
    have e := (grow.trans_lt wth).trans_le (mul_le_mul_of_nonneg_right lg.le (Nat.cast_nonneg _))
    rw [← Real.exp_log (show (0:ℝ) < 2 by norm_num),← Real.exp_nat_mul,← Real.exp_add,
      Real.exp_lt_exp]
    dsimp [ell]
    nlinarith only [e]
  have large (ij : ℕ × ℕ) (hi : ij ∈ treeIndices Q (Real.exp (ell*D.qhi)) z Y) :
      1 ≤ oddBoxTop (Real.exp (ell*D.qhi)) ij.1 ∧ 1 ≤ oddBoxTop (0.10331*Y) ij.2 := by
    obtain ⟨q,hq,eq⟩ := mem_image.mp (mem_product.mp hi).1
    obtain ⟨j,hj,ej⟩ := mem_image.mp (mem_product.mp hi).2
    obtain ⟨hj, sml, ne⟩ := mem_filter.mp hj
    have bound : (j:ℝ) ≤ 0.10331*Y := le_of_lt (lt_of_not_ge (fun contra =>
      ne (oddAxis_support rs z Y (by linarith only [big]) j hj contra)))
    rw [← eq,← ej]
    exact ⟨(by exact_mod_cast (bounds q hq).1.pos : (1:ℝ) ≤ q).trans
      (oddBin_mem _ q (bounds q hq).1.pos (bounds q hq).2.2.le).2,
      (by exact_mod_cast (show 1 ≤ j by omega) : (1:ℝ) ≤ j).trans
        (oddBin_mem _ j (by omega) bound).2⟩
  have dc : (1/10:ℝ)≤r.delta := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr δ0
  have dh : (r.delta:ℝ)≤1/2 := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr δh
  have ph : (23:ℝ)≤D.hiL := by exact_mod_cast cap
  have lg : log (n:ℝ)≤D.hiL := by
    rw [nEq,Real.log_exp]
    linarith
  have eql : exp (ell*D.level) = Y := by rw [← levEq,← cutEq]
  have cgrid := fee_grid Q (ell*D.qhi) z Y D.depth outer den D.hiL α r.delta _ n
    (by linarith only [big]) hn den0 (by linarith) ap.le dc dh lg ph
    (dyadic_depth Q _ _ D.depth dep (fun q hq=>⟨(bounds q hq).1.pos,(bounds q hq).2.1,(bounds q hq).2.2.le⟩)) large
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have scale : 0<ell/(2*(n:ℝ)) := div_pos ep (mul_pos (by norm_num) np)
  have dec := checkedDensity D t lo hi ell ep.ne' qs.ne' density
  have ref := (reflected bits D outer r.delta job.block.oscillation t lo hi pay).le
  change den = _ at dec
  rw [←dec] at ref
  have re (q : ℚ) : (D.tau:ℝ)*q*t = ell*q := by dsimp only [ell]; ring
  have eqN := normalize_grid outer D.depth ((D.tau:ℝ)*D.qhi) ((D.tau:ℝ)*D.level)
    (10331/100000) den D.hiL α D.tau r.delta t (by norm_num) (by linarith)
  rw [re,re,eql,←nEq,←xEq] at eqN
  have tr := mul_le_mul_of_nonneg_right cgrid scale.le
  rw [show (0.10331:ℝ)=10331/100000 by norm_num] at tr
  rw [mul_div_assoc] at eqN
  rw [eqN] at tr
  have count := rowPrimeRate D pe Q t lo hi lo0 tau0 qlo0 order width tier bounds
  have wg : (∑ q∈Q, |w q|) ≤ exp ((D.tau:ℝ)*D.qhi*t)*(D.primeRate:ℝ)*D.amplitude :=
    (sum_le_sum aw).trans (by simpa only [sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right count ap.le)
  have sm : (∑ q∈Q, |w q|)*64*(ell/(2*(n:ℝ))) ≤ smallNormalized D t := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right wg (by norm_num : (0:ℝ)≤64)) scale.le).trans_eq
    rw [nEq]
    unfold smallNormalized
    rw [sub_mul,Real.exp_sub,show (1/2:ℝ)*t=t/2 by ring]
    dsimp [ell]
    ring
  rw [model]
  apply oddTreeGridSmooth pe rs r job.block lev cut outer n hn (by linarith) dh
    (ell*D.qlo) (ell*D.qhi) y (y-7/10) D.hiL α (by rw [jlo,cutEq]) (by rw [jhi,cutEq])
    (mul_le_mul_of_nonneg_left ord ep.le) (by linarith only [sL]) y0 sL
    (by linarith only [y0,Real.log_two_lt_d9]) (by linarith only [big]) nearQ nearD ap aw
  apply (le_of_mul_le_mul_right _ scale)
  rw [add_mul]
  apply ((add_le_add sm tr).trans ref).trans_eq
  unfold BandRow.unitMass
  rw [rt]
  change _ = (1-(r.delta:ℝ))*(2*(n:ℝ))/ell*(job.block.oscillation:ℝ)*(ell/(2*(n:ℝ)))
  field_simp
  <;> ring

structure Tile where
  data : OddIntervalData
  outer : Bool

def tileCheck (r : BandRow) (job : BlockJob) (lev cut : ℚ) (t : Tile) (bits : ℕ) :=
  geometry t.data r job lev cut && checkDensity t.data &&
    receipt bits t.data t.outer r.delta job.block.oscillation

theorem paid_list (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (r : BandRow) (adm : r.Admissible) (degree : r.DegreeOK) (job : BlockJob) (lev cut H : ℚ)
    (tiles : List Tile) (bits : ℕ) (top : r.hi=some H)
    (cover : coversSlabs (fun s : Tile=>s.data.loL) (fun s=>s.data.hiL) r.lo H tiles=true)
    (all : ∀ s∈tiles, tileCheck r job lev cut s bits=true) : OscillationJob r job := by
  apply boundedRowOfSlabs r (fun n=>job.model.paysOscillation r n job.block)
    (fun s : Tile=>s.data.loL) (fun s=>s.data.hiL) tiles H top cover
  intro s hs
  have h := all s hs
  simp only [tileCheck,Bool.and_eq_true] at h
  exact paid_at pe rs r adm degree job lev cut s.data s.outer bits h.1.1 h.1.2 h.2

#print axioms paid_at
#print axioms paid_list
end
end LegendreP2.Proofs.S8SmoothMoments
