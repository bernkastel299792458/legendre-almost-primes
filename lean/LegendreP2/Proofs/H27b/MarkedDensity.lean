import LegendreP2.Proofs.H27b.MarkedSupport
import LegendreP2.Proofs.H27b.MarkedFourier

/-! S5 MAIN_S5 §2. Each Fourier block uses one lower Rosser tree for all
of its fine intervals. A table lookup bounds the total loss of that tree.
Every fine price then uses the Greaves amplitude at its own left endpoint. -/
noncomputable section
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27

def mixedLower (r : BandRow) (d : ℚ) : ℚ :=
  (112288/100000)*(1-RosserPrice.price .lower (d/(r.tau*r.b)))/(2*r.b)

def markedDensityCheck (i : S5Index) (c : S5Cell) (d : ℚ) (book : S5Cell → MarkedBlock) : Bool :=
  let r := s5Row i
  let s := d/(r.tau*r.b)
  let amp := markAmp r c.hi
  decide (r.a ≤ c.lo ∧ 0 ≤ r.curve ∧ 1/3 ≤ r.U ∧ 0 < r.b ∧ 0 < c.lo ∧
    2 ≤ r.tau*c.lo*r.lo ∧ 28 ≤ r.tau*r.b*r.lo ∧ 100 ≤ d*r.lo ∧
    2 ≤ s ∧ 0 ≤ amp ∧ RosserPrice.price .lower s ≤ 1) &&
  markedCover c.lo c.hi (book c).steps &&
  (book c).steps.all (fun e => decide (0 ≤ e.lo ∧ 0 ≤ markAmp r e.lo ∧
    markAmp r e.lo ≤ amp ∧ markedMoney e.mainNum ≤ markAmp r e.lo * mixedLower r d))

private theorem commonLower (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (i : S5Index)
    (c : S5Cell) (d : ℚ) (book : S5Cell → MarkedBlock) (n : ℕ)
    (hc : (s5Row i).Contains (logX n)) (ok : markedDensityCheck i c d book = true) :
    let r := s5Row i
    let z := (r.kernel n).Z
    let Y := Real.exp ((d:ℝ)*logX n)
    2 < r.cut n c.lo ∧ 2 < z ∧ ∃ tags,
      ModulusCap .lower tags z Y (0.10331*Y) ∧
      r.unitMass n * (mixedLower r d:ℝ) ≤ (n:ℝ)*densityMain .lower (oddPrimes z) tags Y := by
  dsimp only
  let r := s5Row i
  let L := logX n
  let z := (r.kernel n).Z
  let Y := Real.exp ((d:ℝ)*L)
  let s := d/(r.tau*r.b)
  let loss := RosserPrice.price .lower s
  simp only [markedDensityCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,_,_,hb,hloC,h2,h28,h100,hs,_,hloss⟩,_⟩,_⟩ := ok
  have ht : (0:ℝ) < r.tau := Rat.cast_pos.mpr (s5Frozen i).tau
  have hlo : (0:ℝ) < r.lo := Rat.cast_pos.mpr (s5Frozen i).lo
  have hL : (r.lo:ℝ) ≤ L := hc.1
  have hLp := hlo.trans_le hL
  have hb' : (0:ℝ) < r.b := Rat.cast_pos.mpr hb
  have hd : (0:ℝ) < d := by
    have h : (100:ℝ) ≤ (d:ℝ)*r.lo := by exact_mod_cast h100
    exact pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) h) hlo.le
  have cut (a : ℚ) : r.cut n a = Real.exp ((r.tau:ℝ)*a*L) := by
    change Real.exp ((r.tau:ℝ)*L) ^ (a:ℝ) = _
    rw [← Real.exp_mul]
    congr 1
    ring
  have ze : z = Real.exp ((r.tau:ℝ)*r.b*L) := cut _
  have zz : 0 < z := ze ▸ Real.exp_pos _
  have lz : Real.log z = (r.tau:ℝ)*r.b*L := by rw [ze,Real.log_exp]
  have hlog : 28 ≤ Real.log z := by
    rw [lz]
    exact (show (28:ℝ) ≤ (r.tau:ℝ)*r.b*r.lo by exact_mod_cast h28).trans
      (mul_le_mul_of_nonneg_left hL (mul_pos ht hb').le)
  have ly : 100 ≤ (d:ℝ)*L := (show (100:ℝ) ≤ (d:ℝ)*r.lo by exact_mod_cast h100).trans
    (mul_le_mul_of_nonneg_left hL hd.le)
  have hrat : (s:ℝ) = (d:ℝ)/((r.tau:ℝ)*r.b) := by simp [s]
  have hs' : 2 ≤ (s:ℝ) := by exact_mod_cast hs
  have hsqrt : z ≤ Real.sqrt Y := by
    apply Real.le_sqrt_of_sq_le
    rw [ze,sq,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [hrat,le_div_iff₀ (mul_pos ht hb')] at hs'
    nlinarith only [mul_le_mul_of_nonneg_right hs' hLp.le]
  have ratlog : Real.log Y/Real.log z = (s:ℝ) := by
    rw [show Real.log Y = (d:ℝ)*L from Real.log_exp _,lz,hrat]
    field_simp [ht.ne',hb'.ne',hLp.ne']
  obtain ⟨tags,cap,hdens⟩ := base_density_strong pe rs z Y s loss zz hlog
    (by dsimp [Y]; linarith only [ly,Real.add_one_le_exp ((d:ℝ)*L)]) hsqrt ratlog hs'
    (RosserPrice.price_sound rs .lower s loss hs le_rfl) (by exact_mod_cast hloss)
  refine ⟨?_, ?_, tags,cap,?_⟩
  · rw [cut]
    have h := (show (2:ℝ) ≤ (r.tau:ℝ)*c.lo*r.lo by exact_mod_cast h2).trans
      (mul_le_mul_of_nonneg_left hL (mul_pos ht (Rat.cast_pos.mpr hloC)).le)
    linarith only [h,Real.add_one_le_exp ((r.tau:ℝ)*c.lo*L)]
  · linarith only [hybridThreshold.trans_le
      ((Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log zz))]
  · apply le_trans _ (mul_le_mul_of_nonneg_left hdens (Nat.cast_nonneg n))
    have mass : r.unitMass n = 2*n/((r.tau:ℝ)*L) := by
      simp only [BandRow.unitMass,show r.delta = 0 from (s5Frozen i).hard,Rat.cast_zero,sub_zero,one_mul,L]
    rw [mass,lz]
    change _ * (((112288/100000)*(1-loss)/(2*r.b):ℚ):ℝ) ≤ _
    push_cast
    apply le_of_eq
    field_simp [ht.ne',hb'.ne',hLp.ne']
    <;> ring

theorem markedB_checked (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (i : S5Index) (book : S5Cell → MarkedBlock) (c : S5Cell) (d : ℚ) (freq : ℕ → ℕ)
    (hf : c.method.isAbsolute = false) (ok : markedDensityCheck i c d book = true)
    (hK : ∀ n, 1 ≤ freq n)
    (shell : MarkedShellJob i c d (markAmp (s5Row i) c.hi) (markedMoney (book c).fee) freq) :
    S5MarkedCell i (markedModel i book) c := by
  let r := s5Row i
  have facts := ok
  simp only [markedDensityCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at facts
  obtain ⟨⟨⟨ha,hC,hU,_,_,_,_,_,_,hA,_⟩,fit⟩,allSteps⟩ := facts
  apply markedFourier_fromWitness rs f i book c d _ freq hf ha hA hK fit _ _ shell
  · intro n _ hc
    have h := commonLower pe rs i c d book n hc ok
    exact ⟨h.1,h.2.1⟩
  · intro n _ hc
    obtain ⟨_,_,tags,cap,main⟩ := commonLower pe rs i c d book n hc ok
    refine ⟨tags,cap,?_⟩
    intro s hs p hp
    obtain ⟨hl,hw,hupper,hm⟩ := allSteps s hs
    let w := markAmp r s.lo
    have hw' : 0 ≤ (w:ℝ) := Rat.cast_nonneg.mpr hw
    refine ⟨w,hw',markAmp_le i n p hc s.lo hl (axis_mem.mp hp).2.1 hU hC,
      Rat.cast_le.mpr hupper,?_⟩
    have hmoney : (markedMoney s.mainNum:ℝ) ≤ (w:ℝ)*(mixedLower r d:ℝ) := by exact_mod_cast hm
    have h := mul_le_mul_of_nonneg_left hmoney (s5Mass_nonneg i n hc)
    exact h.trans ((by ring : r.unitMass n*((w:ℝ)*(mixedLower r d:ℝ)) =
      (w:ℝ)*(r.unitMass n*(mixedLower r d:ℝ))).le.trans (mul_le_mul_of_nonneg_left main hw'))

end LegendreP2.Proofs.H27b
