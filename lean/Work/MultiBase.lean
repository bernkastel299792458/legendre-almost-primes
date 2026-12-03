import PhaseScalar
namespace K1Multi
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G25 Q7 Finset Real
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option Elab.async false
abbrev r := K1Square.r
def ell (n : ℕ) : ℝ := (r.tau:ℝ)*logX n
def P (n : ℕ) (b : OuterBlock) := (LegendreInputs.primesLT (r.cut n b.hi)).filter (fun q : ℕ => r.cut n b.lo ≤ (q:ℝ))
def aux (b : OuterBlock) : AbelStep := ⟨b.lo,b.hi,1,knotTierError (r.lo*r.tau*b.lo),knotLogUpper b.lo b.hi⟩
def H (b : OuterBlock) := abelCharge (knotTierError (r.lo*r.tau*b.hi)) 0 [aux b]
def changeFee (j : BlockJob) (fee : ℚ) : BlockJob := {j with block := {j.block with oscillation:=fee}}
def κ (F G : ℚ) := F^2*(phaseConst 10 1000000)/(4*r.delta*(1-r.delta)*G^2)
def test (b : OuterBlock) (g d A B F G rate : ℚ) := decide
  (0 ≤ b.lo ∧ 0 ≤ g ∧ 0 < G ∧ 0 ≤ F ∧ G ≤ g*(r.tau*A)+d ∧
  0 ≤ κ F G ∧ H25.lpAmp r (aux b)*κ F G*(r.tau*B) ≤ rate)

theorem ell_bounds (n : ℕ) (hn : 1≤n) (hc : r.Contains (logX n)) :
    (K1Square.lo:ℝ) ≤ ell n ∧ ell n ≤ (K1Square.hi:ℝ) := by
  have hr : RowFacts r 372 n := ⟨hn, by decide +kernel, by decide +kernel, rfl, by decide +kernel, hc⟩
  exact ⟨hr.ell_lo,hr.ell_hi⟩

theorem radius (rad : ℚ) (ok : 0 ≤ rad ∧ 20 ≤ K1Square.lo*rad ∧ K1Square.hi*rad ≤ 80)
    (n : ℕ) (hn : 1≤n) (hc : r.Contains (logX n)) :
    1000000 ≤ r.cut n rad ∧ r.cut n rad + 1 ≤ (10000:ℝ)^11 := by
  obtain ⟨hl,hu⟩ := ell_bounds n hn hc
  have rpos := (Rat.cast_nonneg (K:=ℝ)).mpr ok.1
  have l : (20:ℝ) ≤ (K1Square.lo:ℝ)*rad := by exact_mod_cast ok.2.1
  have u : (K1Square.hi:ℝ)*rad ≤ 80 := by exact_mod_cast ok.2.2
  have b1 : (1000000:ℝ) < exp 20 := by interval_cert 24 15
  have b2 : exp 80 + 1 < (10000:ℝ)^11 := by interval_cert 40 18
  rw [Q7.cut_eq_exp]
  exact ⟨b1.le.trans (Real.exp_le_exp.mpr (l.trans (mul_le_mul_of_nonneg_right hl rpos))),
    (add_le_add_left (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hu rpos).trans u)) 1).trans b2.le⟩

theorem size (b : OuterBlock) (rad B F : ℚ) (T : r.tau*(b.hi+2*rad)=63/125)
    (ef : exp ((1/250)*(B:ℝ)) ≤ 2*(F:ℝ)) (n q : ℕ) (hn : 1≤n)
    (hu : logX n ≤ (B:ℝ)) (hq : q∈P n b) :
    (r.cut n rad)^2*q ≤ 2*n*(F:ℝ) := by
  have upper : (q:ℝ) ≤ r.cut n b.hi := (G22.mem_primesLT_iff.mp (mem_filter.mp hq).1).2.le
  have lev := congrArg (fun x : ℚ => (x:ℝ)) T
  push_cast at lev
  have E : (r.tau:ℝ)*logX n*b.hi +
      ((r.tau:ℝ)*logX n*rad + (r.tau:ℝ)*logX n*rad) = (1/250)*logX n+logX n/2 := by
    linear_combination logX n * lev
  have hnp : (0:ℝ)<n := by exact_mod_cast hn
  have en : exp (logX n / 2) = n := by
    unfold logX
    rw [Real.log_pow]
    norm_num
    exact Real.exp_log hnp
  have cap := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 1/250))).trans ef
  apply (mul_le_mul_of_nonneg_left upper (sq_nonneg _)).trans
  rw [mul_comm ((r.cut n rad)^2),Q7.cut_eq_exp,Q7.cut_eq_exp,pow_two,← Real.exp_add,← Real.exp_add,E,Real.exp_add,en]
  nlinarith [mul_le_mul_of_nonneg_right cap hnp.le]

theorem amplitude (b : OuterBlock) (blo : 0≤b.lo) (n q : ℕ) (hn : 1≤n)
    (hc : r.Contains (logX n)) (hq : q∈P n b) :
    0 ≤ (r.kernel n).W - (r.kernel n).w q ∧ (r.kernel n).W - (r.kernel n).w q ≤ (H25.lpAmp r (aux b) : ℝ) := by
  have xpos : 0 < ell n := ((Rat.cast_pos (K:=ℝ)).mpr (by decide +kernel : 0<K1Square.lo)).trans_le (ell_bounds n hn hc).1
  have hleft := (mem_filter.mp hq).2
  have tlo : (b.lo:ℝ) ≤ Real.log q / Real.log (r.kernel n).D := by
    change (b.lo:ℝ) ≤ Real.log q / Real.log (Real.exp (ell n))
    rw [Real.log_exp,le_div_iff₀ xpos,mul_comm]
    rw [G25.cut_exponential] at hleft
    change (r.tau:ℝ)*logX n*(b.lo:ℝ) ≤ Real.log (q:ℝ)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hleft
  have hcoef : 0 ≤ (r.curve:ℝ)*9*((r.U:ℝ)-1/3) := by
    have c := (Rat.cast_nonneg (K := ℝ)).mpr (by decide +kernel : 0 ≤ r.curve*9*(r.U-1/3))
    push_cast at c
    exact c
  refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
  dsimp only [H25.lpAmp,aux]
  push_cast
  apply sub_le_sub_left
  apply min_le_min le_rfl (min_le_min (sub_le_sub_right tlo _) _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Rat.cast_nonneg.mpr blo) tlo 2) hcoef

theorem slab (j : BlockJob) (rad cut g d A B F G rate : ℚ)
    (T : r.tau*(j.block.hi+2*rad)=63/125) (model : j.model=.square rad cut 1)
    (bounds : 0 ≤ rad ∧ 20 ≤ K1Square.lo*rad ∧ K1Square.hi*rad ≤ 80)
    (gram_lb : ∀ x : ℝ, (K1Square.lo:ℝ) ≤ x →
      (g:ℝ)*x+d ≤ gram (gramSupport (exp (rad*x)) (exp (cut*x))))
    (ef : exp ((1/250)*(B:ℝ)) ≤ 2*(F:ℝ)) (ok : test j.block g d A B F G rate = true)
    (n q : ℕ) (hn : 1≤n) (hc : r.Contains (logX n)) (hq : q∈P n j.block)
    (hl : (A:ℝ) ≤ logX n) (hu : logX n ≤ (B:ℝ)) :
    j.model.remainderAt r n q ≤ r.unitMass n * (rate:ℝ) / q := by
  obtain ⟨blo,g0,G0,F0,gg,k0,chk⟩ := of_decide_eq_true ok
  have τ : (0:ℝ) ≤ r.tau := Rat.cast_nonneg.mpr (by decide +kernel)
  have lo := mul_le_mul_of_nonneg_left hl τ
  have hi := mul_le_mul_of_nonneg_left hu τ
  have gg' := (Rat.cast_le (K:=ℝ)).mpr gg
  push_cast at gg'
  have hg : (G:ℝ) ≤ gram (gramSupport (r.cut n rad) (r.cut n cut)) := by
    rw [Q7.cut_eq_exp,Q7.cut_eq_exp,mul_comm ((r.tau:ℝ)*logX n) (rad:ℝ),mul_comm ((r.tau:ℝ)*logX n) (cut:ℝ)]
    exact gg'.trans ((add_le_add_left (mul_le_mul_of_nonneg_left lo (Rat.cast_nonneg.mpr g0)) _).trans (gram_lb _ (ell_bounds n hn hc).1))
  have qq : 0 < q := (G22.mem_primesLT_iff.mp (mem_filter.mp hq).1).1.pos
  obtain ⟨rad0,rad1⟩ := radius rad bounds n hn hc
  have δ0 : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2 := by change 0 < ((19/100:ℚ):ℝ) ∧ ((19/100:ℚ):ℝ) ≤ 1/2; norm_num
  have t := K1Phase.phase_scalar r n q (r.cut n rad) (r.cut n cut) G F 10 1000000 hn qq δ0
    (by linarith) (Rat.cast_pos.mpr G0) hg (Rat.cast_nonneg.mpr F0) (size j.block rad B F T ef n q hn hu hq)
    (by decide) rad0 rad1
  have castK : (κ F G:ℝ) = (F:ℝ)^2 * (phaseConst 10 1000000:ℝ) / (4*r.delta*(1-r.delta)*(G:ℝ)^2) := by
    unfold κ; push_cast; rfl
  rw [←castK] at t
  obtain ⟨a0,a1⟩ := amplitude j.block blo n q hn hc hq
  have rr : 0 ≤ (κ F G:ℝ) := Rat.cast_nonneg.mpr k0
  have m0 : 0 ≤ (1-(r.delta:ℝ))*(2*n)/q := by
    exact div_nonneg (mul_nonneg (by linarith [δ0.2]) (by positivity)) (Nat.cast_nonneg _)
  have phase : j.model.remainderAt r n q = ((r.kernel n).W-(r.kernel n).w q) *
      squarePhase r n q (gramSupport (r.cut n rad) (r.cut n cut)) := by
    rw [model]
    simp only [OuterKernel.remainderAt,Rat.cast_one,mul_one,G25.squarePhase,Nat.cast_mul]
  have x0 : 0 < ell n := ((Rat.cast_pos (K:=ℝ)).mpr (by decide +kernel : 0<K1Square.lo)).trans_le (ell_bounds n hn hc).1
  have budget := (Rat.cast_le (K:=ℝ)).mpr chk
  push_cast at budget
  have prod : ((r.kernel n).W-(r.kernel n).w q) * (κ F G:ℝ) * ell n ≤ (rate:ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a1 rr) x0.le).trans
    ((mul_le_mul_of_nonneg_left hi (mul_nonneg (a0.trans a1) rr)).trans budget)
  have frac := (le_div_iff₀ x0).mpr prod
  calc
    _ = _ := phase
    _ ≤ _ := mul_le_mul_of_nonneg_left t a0
    _ = ((1-(r.delta:ℝ))*(2*n)/q)*(((r.kernel n).W-(r.kernel n).w q)*(κ F G:ℝ)) := by ring
    _ ≤ ((1-(r.delta:ℝ))*(2*n)/q)*((rate:ℝ)/ell n) := mul_le_mul_of_nonneg_left frac m0
    _ = _ := by unfold BandRow.unitMass ell; ring

theorem pays (pe : LegendreInputs.PrimeEstimates) (j : BlockJob) (rate fee : ℚ)
    (knots : 0 < j.block.lo ∧ stepsFit j.block.lo [aux j.block] j.block.hi=true ∧
      [aux j.block].all (knotStep r)=true ∧ 7 ≤ r.lo*r.tau*j.block.hi)
    (check : 0 ≤ rate ∧ rate*H j.block ≤ fee)
    (per : OnRow r fun n => ∀ q∈P n j.block, j.model.remainderAt r n q ≤ r.unitMass n * (rate:ℝ) / q) :
    OscillationJob r (changeFee j fee) := by
  intro n hn hc
  have h := Q7.pairAbel pe r n hc (by decide +kernel) (K1Frozen.geometry n hn hc).1.base
    [aux j.block] j.block.lo j.block.hi knots.1 knots.2.1 knots.2.2.1 knots.2.2.2
    (fun p => 1/(p:ℝ)) (fun p => by positivity) (by
      intro t ht p _ _ _
      obtain rfl := List.mem_singleton.mp ht
      simp [aux]) (P n j.block) (by
      intro p hp
      have hp' := G22.mem_primesLT_iff.mp (mem_filter.mp hp).1
      exact ⟨hp'.1,(mem_filter.mp hp).2,hp'.2⟩)
  change ∑ q ∈ P n j.block, j.model.remainderAt r n q ≤ r.unitMass n * (fee:ℝ)
  have cash := (Rat.cast_le (K:=ℝ)).mpr check.2
  push_cast at cash
  have rr := (Rat.cast_nonneg (K:=ℝ)).mpr check.1
  have mass := (K1Frozen.geometry n hn hc).2.le
  calc
    _ ≤ ∑ q ∈ P n j.block, r.unitMass n * (rate:ℝ) / q := sum_le_sum fun q hq => per n hn hc q hq
    _ = r.unitMass n*(rate:ℝ) * ∑ q ∈ P n j.block, 1/(q:ℝ) := by rw [mul_sum]; apply sum_congr rfl; intro q _; ring
    _ ≤ r.unitMass n*(rate:ℝ) * (H j.block:ℝ) := mul_le_mul_of_nonneg_left h (mul_nonneg mass rr)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left cash mass

#print axioms slab
#print axioms pays
end
end K1Multi
