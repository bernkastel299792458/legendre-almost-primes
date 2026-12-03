import SquareMarkMesh
namespace K1Next.Wide.SquareMarks
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 Finset Real
noncomputable section
set_option maxHeartbeats 0
def jobCheck (r : BandRow) (j : BlockJob) (v : Primary) (fee : ℚ) : Bool :=
  decide (j.model=.square v.rad v.cut 1 ∧ 0<v.rad+v.gain) &&
  j.block.steps.all (fun s=>squareCellOK r s v.rad v.cut && decide
    (j.block.lo ≤ s.lo ∧ s.hi ≤ j.block.hi ∧ 0 ≤ s.lo ∧ fee ≤ s.height ∧
     oddAmplitude r s.lo ≤ (s.height-fee)*(v.rad+v.gain)))

theorem funded (r : BandRow) (adm : r.Admissible) (deg : r.DegreeOK) (j : BlockJob) (v : Primary) (fee : ℚ)
    (denom : restrictedSlope r v.rad v.cut v.gain) (pairs : MarkRate r j v fee) (h : jobCheck r j v fee=true) :
    ∀ s∈j.block.steps, PrimeHeightJob r j s := by
  obtain ⟨m,hs⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨model,vp⟩ := of_decide_eq_true m
  intro s mem
  obtain ⟨geo,aff⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hs s mem)
  obtain ⟨left,right,zero,room,capacity⟩ := of_decide_eq_true aff
  have valid : OnRow r fun n=>(r.kernel n).Valid := fun n hn hc=>(G21.band_geometry r n hn hc adm deg).1
  apply squareCell_price H25.squareAPI r j s v.rad v.cut model geo valid
  · have d := (Rat.cast_le (K:=ℝ)).mpr adm.2.2.2.2.1
    push_cast at d
    exact ⟨Rat.cast_nonneg.mpr adm.2.2.2.1,d⟩
  intro n hn hc q hq hl
  let k := r.kernel n
  let ell := (r.tau:ℝ)*logX n
  let S := gramSupport (r.cut n v.rad) (r.cut n v.cut)
  have rt := (Rat.cast_pos (K:=ℝ)).mpr adm.2.1
  have et : 0<ell := mul_pos rt ((Rat.cast_pos.mpr adm.1).trans_le hc.1)
  obtain ⟨qcap,prime⟩ := Nat.mem_primesBelow.mp hq
  have qp : 0<(q:ℝ) := by exact_mod_cast prime.pos
  have ec (a : ℚ) : r.cut n a=exp ((a:ℝ)*ell) := by
    change exp ell ^ (a:ℝ)=_;rw [←Real.exp_mul,mul_comm]
  have monotone (a b : ℚ) (ab : a ≤ b) : r.cut n a ≤ r.cut n b := by
    rw [ec,ec];exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr ab) et.le)
  have member : q∈LegendreInputs.primesLT (r.cut n j.block.hi) :=
    Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr ((Nat.lt_ceil.mp qcap).trans_le (monotone _ _ right)),prime⟩
  have pairCap := pairs n hn hc q member ((monotone _ _ left).trans hl)
  have gp := (Rat.cast_pos (K:=ℝ)).mpr vp
  push_cast at gp
  have bound := denom n hn hc
  have pos : 0<gram S := (mul_pos gp et).trans_le bound
  have W := amplitude_le r n q s (valid n hn hc) prime.pos zero hl
  have quote := (Rat.cast_le (K:=ℝ)).mpr capacity
  push_cast at quote
  have spare := sub_nonneg.mpr ((Rat.cast_le (K:=ℝ)).mpr room)
  have cost : (k.W-k.w q)*ell ≤ ((s.height:ℝ)-fee)*gram S := by
    calc _ ≤ (((s.height:ℝ)-fee)*(v.rad+v.gain))*ell := mul_le_mul_of_nonneg_right (W.trans quote) et.le
         _ = ((s.height:ℝ)-fee)*(((v.rad:ℝ)+v.gain)*ell) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left bound spare
  have norm := (div_le_div_iff₀ pos et).mpr cost
  let H := (1-(r.delta:ℝ))*(2*n)/q
  have H0 : 0 ≤ H := by
    have δ := (Rat.cast_le (K:=ℝ)).mpr adm.2.2.2.2.1
    push_cast at δ
    dsimp [H];apply div_nonneg (mul_nonneg (by linarith only [δ]) (by positivity)) qp.le
  have base : (k.W-k.w q)*(H*(1/gram S)) ≤ r.unitMass n*((s.height:ℝ)-fee)/q := by
    calc _ = H*((k.W-k.w q)/gram S) := by ring
         _ ≤ H*(((s.height:ℝ)-fee)/ell) := mul_le_mul_of_nonneg_left norm H0
         _ = _ := by dsimp [H,BandRow.unitMass,ell];ring
  exact (add_le_add base pairCap).trans_eq (by ring)
#print axioms funded
end
end K1Next.Wide.SquareMarks

