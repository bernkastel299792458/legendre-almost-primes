import MarkScale
namespace K1Next.Wide.MovingMarks
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 LegendreP2.Interval Finset
noncomputable section
set_option maxHeartbeats 0
theorem mesh (h : LegendreInputs.PrimeEstimates) (r : BandRow) (j : BlockJob) (lev cut fee : ℚ)
    (adm : r.Admissible) (k : ℕ) (ts : ℕ→Tile) (f : frame r j lev cut fee k ts)
    (bins : ∀ i≤k, (ts i).check r j (edge r ts i)) : OddPairRate r j lev cut fee := by
  intro n hn hc q hq hl
  obtain ⟨hard,Lp,W0,V,z0,a0,last,budget⟩ := f
  have tau := adm.2.1
  let K := r.kernel n
  let ell := (r.tau:ℝ)*logX n
  let L := r.tau*r.lo
  let H := 2*(n:ℝ)/q
  let stop := r.cut n (min cut (lev/3))
  let P := oddMarkedPrimes K stop
  let x (p : ℕ) := Real.log p/ell
  let e := edge r ts
  have cast {a b : ℚ} (c : a≤b) : (a:ℝ)≤b := Rat.cast_le.mpr c
  have lb : (L:ℝ) ≤ ell := by
    simpa [L,ell] using (mul_le_mul_of_nonneg_left hc.1 (Rat.cast_nonneg.mpr tau.le))
  have ep := (Rat.cast_pos.mpr Lp : 0 < (L:ℝ)).trans_le lb
  have Hn : 0 ≤ H := by dsimp [H]; positivity
  have ec (a : ℚ) : r.cut n a = Real.exp ((a:ℝ)*ell) := by
    change Real.exp ell ^ (a:ℝ) = _; rw [← Real.exp_mul,mul_comm]
  obtain ⟨qlim,prq⟩ := Nat.mem_primesBelow.mp hq
  have qp : 0 < (q:ℝ) := by exact_mod_cast prq.pos
  have right := ((Real.log_lt_iff_lt_exp qp).mpr ((Nat.lt_ceil.mp qlim).trans_eq (ec _))).le
  have gt := (Real.le_log_iff_exp_le qp).mpr ((ec _).symm.le.trans hl)
  have logD : Real.log K.D = ell := Real.log_exp _
  have cover (p : ℕ) (pp : p∈P) : p.Prime ∧ (r.a:ℝ) ≤ x p ∧ x p < (ts k).hi := by
    obtain ⟨mem,low⟩ := mem_filter.mp pp
    obtain ⟨stop,pr⟩ := Nat.mem_primesBelow.mp mem
    have zp : 0 < (p:ℝ) := by exact_mod_cast pr.pos
    have z : K.z = Real.exp ((r.a:ℝ)*ell) := ec _
    have hi := Nat.lt_ceil.mp stop
    change (p:ℝ)<r.cut n (min cut (lev/3)) at hi
    rw [ec] at hi
    exact ⟨pr,(le_div_iff₀ ep).mpr ((Real.le_log_iff_exp_le zp).mpr (z ▸ low)),
      ((div_lt_iff₀ ep).mpr ((Real.log_lt_iff_lt_exp zp).mpr hi)).trans_le (cast last)⟩
  have sorted (i : ℕ) (hi : i≤k+1) (j' : ℕ) (hj : j'≤k+1) (ord : i≤j') : e i ≤ e j' := by
    induction j' with
    | zero => simpa [Nat.eq_zero_of_le_zero ord]
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le ord with rfl | small
      · exact le_rfl
      · exact (ih ((Nat.le_succ j).trans hj) (Nat.le_of_lt_succ small)).trans
          (bins j (Nat.le_of_succ_le_succ hj)).2.1

  have rateNonneg (i : ℕ) (ik : i≤k) : 0≤((ts i).rate r:ℝ) := by
    obtain ⟨_,_,_,_,peak,_,gp,_⟩ := bins i ik
    apply Rat.cast_nonneg.mpr
    unfold Tile.rate
    positivity
  have summed := joinedPrimeBands h k P x
    (fun p => K.w p*quotientTotal r n (q*p) (fun b => siftIndicator b q))
    e (fun i => (ts i).rate r) (fun i => 1/(e i*L)^3) (fun i => (ts i).logRatio)
    (H/ell) L ell (div_nonneg Hn ep.le) ⟨Rat.cast_pos.mpr Lp,lb⟩ sorted
    (fun p pp => (cover p pp).2) (by
      intro i hi
      have cs : 0 < e i ∧ 11 ≤ e i*L := by
        cases i with
        | zero => exact ⟨a0,(bins 0 (Nat.zero_le k)).2.2.1⟩
        | succ i =>
          have z := bins i (Nat.le_of_succ_le_succ hi)
          exact ⟨z.1.trans_le z.2.1,z.2.2.2.1⟩
      exact ⟨Rat.cast_pos.mpr cs.1,by exact_mod_cast cs.2,by push_cast <;> exact le_rfl⟩) (by
      intro i hi
      have ik := Nat.le_of_lt_succ (mem_range.mp hi)
      obtain ⟨ap,ab,_,_,_,lo,_⟩ := bins i ik
      have l := cast lo
      rw [Rat.cast_div] at l
      exact ⟨rateNonneg i ik,(Real.log_le_iff_le_exp (div_pos (Rat.cast_pos.mpr (ap.trans_le ab))
        (Rat.cast_pos.mpr ap))).mpr (l.trans (expPoint_sound 12 _).1)⟩) (by
      intro i hi
      have ik := Nat.le_of_lt_succ (mem_range.mp hi)
      let t := ts i
      let Z := betweenMarks P x (e i) t.hi
      obtain ⟨ap,ab,_,_,peak,_,gp,ck,decay,huge,rp,radEq⟩ := bins i ik

      let R := r.cut n t.rad
      let C := r.cut n j.block.lo
      let support := gramSupport R C
      let G := (t.gram:ℝ)*ell
      let M := Real.exp ((t.hi:ℝ)*ell)
      have gpos := (Rat.cast_pos (K:=ℝ)).mpr gp
      have Gpos : 0<G := mul_pos gpos ep
      have den := slopeFromRay h r adm t.rad j.block.lo t.gain t.witness ck decay n hn hc
      have gram : G≤LegendreP2.Skeleton.gram support := by simpa only [G,Tile.gram,Rat.cast_add] using den
      have large : OnRow r fun x=>(10:ℝ)^16≤r.cut x t.rad := by
        intro x hx row
        have lb' := mul_le_mul_of_nonneg_left row.1 ((Rat.cast_nonneg (K:=ℝ)).mpr tau.le)
        have rlb := mul_le_mul_of_nonneg_left lb' ((Rat.cast_nonneg (K:=ℝ)).mpr rp)
        have wr := (Rat.cast_le (K:=ℝ)).mpr huge
        push_cast at wr
        change _ ≤ Real.exp _ ^ (t.rad:ℝ)
        rw [← Real.exp_mul,mul_comm _ (t.rad:ℝ)]
        exact (by interval_cert 56 32 : (10:ℝ)^16 < Real.exp 38).le.trans
          (Real.exp_le_exp.mpr (wr.trans rlb))
      have closed : divClosed support := G12.support_divClosed (show 1<R by
        have lb := large n hn hc;change (10:ℝ)^16≤R at lb;linarith only [lb])
      have cutoff : ∀ u∈support, ∀ p∈u.primeFactors, (p:ℝ)<q := fun u hu p hp =>
        ((mem_filter.mp hu).2.2.2 p hp).trans_le hl
      let E := (1397/1000:ℝ)*R^2/G^2
      have norm0 : 0≤E := by dsimp [E];positivity
      have norm : (∑ m∈lcmSupport support, |lcmCoeff support (selbergCoeff support) m|) ≤ E := by
        have b := hardBudget_of_signed r t.rad j.block.lo large largeSignedPrice n hn hc
        change (LegendreP2.Skeleton.gram support)^2*_≤(↑(1.397:ℚ):ℝ)*R^2 at b
        rw [Rat.cast_ofScientific] at b
        rw [show (1.397:ℝ)=1397/1000 by norm_num] at b
        apply (le_div_iff₀ (sq_pos_of_pos Gpos)).mpr
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ Gpos.le gram 2) (sum_nonneg fun _ _=>abs_nonneg _)).trans b
      have pband (p : ℕ) (pp : p∈Z) : p.Prime ∧ Real.exp ((e i:ℝ)*ell)≤p ∧ (p:ℝ)<Real.exp (t.hi*ell) := by
        obtain ⟨ins,l,u⟩ := mem_filter.mp pp
        have pr := (cover p ins).1
        have zp : 0 < (p:ℝ) := by exact_mod_cast pr.pos
        exact ⟨pr,(Real.le_log_iff_exp_le zp).mp ((le_div_iff₀ ep).mp l),
          (Real.log_lt_iff_lt_exp zp).mp ((div_lt_iff₀ ep).mp u)⟩
      have price (p : ℕ) (pp : p∈Z) : 0 < p ∧ (p:ℝ) ≤ M ∧ 0 ≤ K.w p ∧ K.w p ≤ t.peak r := by
        obtain ⟨ins,l,u⟩ := mem_filter.mp pp
        obtain ⟨pr,minX,_⟩ := cover p ins
        have c1 := cast z0
        have t0 := cast W0
        push_cast at c1 t0
        have xp := (Rat.cast_pos.mpr a0).le.trans minX
        refine ⟨pr.pos,(pband p pp).2.2.le,?_,?_⟩
        · unfold LegendreP2.Skeleton.Greaves.w; rw [logD]
          exact le_min t0 (le_min (sub_nonneg.mpr ((cast V).trans minX)) (mul_nonneg c1 (sq_nonneg _)))
        · unfold Tile.peak; push_cast; unfold LegendreP2.Skeleton.Greaves.w; rw [logD]
          apply le_min
          · exact ((min_le_right _ _).trans (min_le_right _ _)).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xp u.le 2) c1)
          · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (sub_le_sub_right u.le _)

      have Hp : 0<H := by dsimp [H];positivity
      have paid := stripHarmonic H25.squareAPI r n q support Z K.w M (t.peak r) G E H
        hn prq.pos hard closed cutoff ⟨Hp,le_rfl⟩ ⟨Gpos,gram⟩ ⟨norm0,norm⟩ price
      have sumCap := harmonicSubset Z _ _ (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (cast ab) ep.le)) pband
      have coupled : M*R^2≤H/2 := by
        rw [show R=Real.exp ((t.rad:ℝ)*ell) from ec _]
        exact coupling r n q hn prq.pos t j radEq ell rfl ((Real.exp_log qp).symm.le.trans (Real.exp_le_exp.mpr right))
      have coupledRate := scaledTariff H M R (t.peak r) t.gram ell L Hp gpos
        (Rat.cast_pos.mpr Lp) lb (Rat.cast_nonneg.mpr peak) coupled
      let W := (t.peak r:ℝ)*(1/G+M*E/H)
      have wn : 0≤W := by
        have a := ((Rat.cast_nonneg (K:=ℝ)).mpr peak)
        have m : 0≤M := (Real.exp_pos _).le
        dsimp [W];positivity
      let mass := LegendreInputs.Hleft (Real.exp (t.hi*ell))-LegendreInputs.Hleft (Real.exp (e i*ell))
      have total : 0 ≤ mass := (sum_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))).trans sumCap
      have rate : ell*W ≤ (t.rate r:ℝ) := by
        simpa only [W,G,E,Tile.rate,L,Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using coupledRate
      apply paid.trans ((mul_le_mul_of_nonneg_left sumCap (mul_nonneg Hn wn)).trans ?_)
      change H*W*mass ≤ H/ell*((t.rate r:ℝ)*mass)
      calc _ = (H/ell)*((ell*W)*mass) := by field_simp [ep.ne']
           _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right rate total) (div_nonneg Hn ep.le))
  rw [oddMarks_eq_pairs r n q prq.pos stop]
  apply summed.trans
  have unit : r.unitMass n=(2*n)/ell := by unfold BandRow.unitMass; rw [hard]; simp [ell]
  rw [unit]
  calc
    _ = (H/ell)*(meshFee r k ts:ℝ) := rfl
    _ ≤ (H/ell)*(fee:ℝ) := mul_le_mul_of_nonneg_left (cast budget) (div_nonneg Hn ep.le)
    _ = _ := by dsimp [H]; ring
#print axioms mesh
end
end K1Next.Wide.MovingMarks


