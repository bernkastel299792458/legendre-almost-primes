import LegendreP2.Proofs.H27b.FiniteCert
import LegendreP2.Proofs.H27b.FinitePayment
import LegendreP2.Proofs.H27b.TailAxis
import LegendreP2.Proofs.H27b.RootWindow

/-! S5 ASSEMBLY §2. Use every occupied shell of a finite marked band,
including after restricting to the subset whose lattice error is negative.
The number of shells is bounded using the right endpoint of the row. -/
noncomputable section
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27 Finset

def finiteMarkedRho (r : BandRow) (c : S5Cell) : ℚ :=
  let b := r.lo*(r.tau*c.lo)-7/10
  1/(2*b)+(42/100)/b^3

def finiteMarkedShellCheck (r : BandRow) (right : ℚ) (c : S5Cell) (d amp fee : ℚ)
    (boxes halfK : ℕ) : Bool :=
  decide (0 ≤ c.lo ∧ c.lo ≤ c.hi ∧ 24 ≤ r.lo*(r.tau*c.lo) ∧
    r.tau*(c.hi-c.lo)*right < (69/100)*(boxes:ℚ) ∧
    0 < boxes ∧ 0 < halfK ∧ 0 ≤ amp ∧ 2*finiteMarkedRho r c ≤ 1) &&
  FiniteSlab.Cert.check r.lo right r.tau (r.tau*c.hi) d amp (finiteMarkedRho r c)
    1 boxes (2*halfK) fee

private theorem shellIndices {t₀ t₁ L right : ℝ} (boxes : ℕ) (hl : L ≤ right)
    (ht : t₀ ≤ t₁) (hwidth : (t₁-t₀)*right < (69/100)*(boxes:ℝ)) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 0 < p ∧ Real.exp (t₀*L) ≤ p ∧ (p:ℝ) ≤ Real.exp (t₁*L)) :
    P.image (denShell (Real.exp (t₁*L))) ⊆ range boxes := by
  let V := Real.exp (t₁*L)
  let W := Real.exp (t₀*L)
  have hlog := (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht)).trans_lt hwidth
  have hlog' := mul_le_mul_of_nonneg_right
    (by linarith only [Real.log_two_gt_d9] : 69/100 ≤ Real.log 2) (Nat.cast_nonneg boxes : (0:ℝ) ≤ boxes)
  have hratio : V < W*(2:ℝ)^boxes := by
    have h : V < Real.exp (t₀*L+(boxes:ℝ)*Real.log 2) := by
      apply Real.exp_lt_exp.mpr
      linarith only [hlog, hlog']
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)] at h
    exact h
  rintro j hj
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
  obtain ⟨hpos,hlo,hhi⟩ := hP p hp
  apply mem_range.mpr
  by_contra! hwide
  have den := (denShell_spec hpos hhi).2
  change (p:ℝ) ≤ V/2^denShell V p at den
  have hprod := (le_div_iff₀ (by positivity)).mp den
  have hbase := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hwide
  exact hratio.not_ge ((mul_le_mul hlo hbase (by positivity) (Nat.cast_nonneg p)).trans hprod)

theorem finiteMarkedShell_paid (pe : LegendreInputs.PrimeEstimates) (i : S5Index)
    (right : ℚ) (rightEq : (s5Row i).hi = some right) (c : S5Cell) (d amp fee : ℚ)
    (boxes halfK : ℕ) (ok : finiteMarkedShellCheck (s5Row i) right c d amp fee boxes halfK = true) :
    OnRow (s5Row i) fun n =>
      ∀ P ⊆ axisPrimes ((s5Row i).cut n c.lo) ((s5Row i).cut n c.hi),
        (amp:ℝ)*bandShellPrice P (0.10331*Real.exp ((d:ℝ)*logX n)) ((s5Row i).cut n c.hi)
          n (2*halfK) ≤ (s5Row i).unitMass n*(fee:ℝ) := by
  classical
  intro n hn hc P hP
  let r := s5Row i
  let t₀ := r.tau*c.lo
  let t₁ := r.tau*c.hi
  let V := Real.exp ((t₁:ℝ)*logX n)
  let E := P.image (denShell V)
  let ρ := finiteMarkedRho r c
  obtain ⟨hq,hcert⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hlo,hle,h24,hw,_hboxes,hk,hamp,hρ⟩ := of_decide_eq_true hq
  have τpos := (s5Frozen i).tau
  have left := Rat.cast_pos (K:=ℝ) |>.mpr (s5Frozen i).lo
  have τ := Rat.cast_pos (K:=ℝ) |>.mpr τpos
  have hright : logX n ≤ (right:ℝ) := hc.2 right (by rw [rightEq]; simp)
  have hrate : t₀ ≤ t₁ := mul_le_mul_of_nonneg_left hle τpos.le
  have hr := Rat.cast_le (K:=ℝ) |>.mpr hrate
  have ht₁ := Rat.cast_nonneg (K:=ℝ) |>.mpr (mul_nonneg τpos.le (hlo.trans hle))
  have cutEq (q : ℚ) : r.cut n q = Real.exp (((r.tau*q:ℚ):ℝ)*logX n) := by
    change Real.exp ((r.tau:ℝ)*logX n) ^ (q:ℝ) = _
    rw [← Real.exp_mul, Rat.cast_mul]
    congr 1
    ring
  have hp (p : ℕ) (hi : p ∈ P) : p.Prime ∧ Real.exp ((t₀:ℝ)*logX n) ≤ p ∧ (p:ℝ) ≤ V := by
    obtain ⟨hpr,ha,hb⟩ := axis_mem.mp (hP hi)
    exact ⟨hpr, (cutEq c.lo).symm.le.trans ha, hb.le.trans (cutEq c.hi).le⟩
  have hp24 : (24:ℝ) ≤ (r.lo:ℝ)*(t₀:ℝ) := by exact_mod_cast h24
  obtain ⟨facts,count⟩ := Tail.prime_shells_from pe left hc.1 hp24 hr P hp
  have eqρ : (ρ:ℝ) = 1/(2*((r.lo:ℝ)*(t₀:ℝ)-7/10)) +
      (42/100)/((r.lo:ℝ)*(t₀:ℝ)-7/10)^3 := by simp [ρ,finiteMarkedRho,t₀]
  rw [← eqρ] at facts count
  have hρ0 : 0 ≤ (ρ:ℝ) := by
    rw [eqρ]
    have : 0 < (r.lo:ℝ)*(t₀:ℝ)-7/10 := by linarith only [hp24]
    positivity
  have hsec : E ⊆ range boxes := by
    apply shellIndices boxes hright hr _ P (fun p h => ⟨(hp p h).1.pos,(hp p h).2⟩)
    have hww : (t₁-t₀)*right < (69/100)*(boxes:ℚ) := by
      simpa only [t₁,t₀,← mul_sub] using hw
    simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast] using
      (Rat.cast_lt (K:=ℝ)).mpr hww
  have pay := FiniteSlab.shellBudget n halfK boxes hn ⟨hc.1,hright⟩ left τ hk
    (t₁:ℝ) (d:ℝ) (amp:ℝ) (ρ:ℝ) 1 (fee:ℝ) ht₁ (Rat.cast_nonneg.mpr hamp) hρ0 E hsec
    (fun j => (denSlice P V j).card) (fun j hj => (facts j hj).1)
    (fun j hj => (div_le_iff₀ (by linarith only [(facts j hj).1])).mpr (facts j hj).2.2)
    (count.trans (mul_le_mul_of_nonneg_right
      (show 2*(ρ:ℝ) ≤ 1 by exact_mod_cast hρ) (Real.exp_pos _).le))
    (by simpa only [Rat.cast_one] using FiniteSlab.Cert.sound hcert)
  have mass : r.unitMass n = 2*n/((r.tau:ℝ)*logX n) := by
    simp only [BandRow.unitMass,show r.delta=0 from (s5Frozen i).hard,Rat.cast_zero,sub_zero,one_mul]
  change (amp:ℝ)*bandShellPrice P _ (r.cut n c.hi) n _ ≤ r.unitMass n*(fee:ℝ)
  rw [cutEq c.hi,mass,show (0.10331:ℝ) = 10331/100000 by norm_num]
  exact pay

end LegendreP2.Proofs.H27b
