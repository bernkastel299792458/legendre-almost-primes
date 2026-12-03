import LegendreP2.Proofs.H28.PriceMesh
import LegendreP2.Proofs.H28.PriceSigned
import LegendreP2.Proofs.H28.PriceFinite

/-! S7 §IV. Positive Rosser pair prices using an adaptive or a fixed secondary square. -/

/-! S7 §IV. Certify a positive Rosser pair tariff with a separate
secondary square in each marked-prime bin. The row and its actual
block are inputs of the checker. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 LegendreP2.Interval Finset
noncomputable section

structure RawMarkTile where
  hi : ℚ
  logRatio : ℚ
  maxPrime : ℕ
  gram : ℚ
  error : ℚ

structure OddMeshWitness where
  top : ℚ
  curve : ℚ
  minWidth : ℕ
  logWidth : ℚ

def rawEdge (r : BandRow) (ts : ℕ → RawMarkTile) : ℕ → ℚ
  | 0 => r.a
  | k+1 => (ts k).hi

def RawMarkTile.peak (t : RawMarkTile) (w : OddMeshWitness) (r : BandRow) : ℚ :=
  min (w.curve*t.hi^2) (t.hi-r.V)

def RawMarkTile.rate (t : RawMarkTile) (w : OddMeshWitness) (r : BandRow) : ℚ :=
  (r.tau*w.top)*(t.peak w r * (1/t.gram +
    (t.maxPrime:ℚ)*t.error/w.minWidth))

def RawMarkTile.geometry (t : RawMarkTile) (w : OddMeshWitness) (r : BandRow) (a : ℚ) : Prop :=
  let L := r.tau*r.lo
  0 < a ∧ a ≤ t.hi ∧ 11 ≤ a*L ∧ 11 ≤ t.hi*L ∧ 0 ≤ t.peak w r ∧
    t.hi/a ≤ (expPoint 12 t.logRatio).lo ∧
    (expPoint 16 (t.hi*(r.tau*w.top))).hi ≤ t.maxPrime ∧ 0<t.gram ∧ 0≤t.error
instance (t : RawMarkTile) (w : OddMeshWitness) (r : BandRow) (a : ℚ) :
    Decidable (t.geometry w r a) := by unfold RawMarkTile.geometry; infer_instance

def RawMarkTile.check (t : RawMarkTile) (s : SecondaryReceipt) (w : OddMeshWitness) (r : BandRow) (lo a : ℚ) : Prop :=
  t.geometry w r a ∧ s.cutLog ≤ lo*(r.tau*r.lo) ∧ s.check ∧
    10^16 ≤ s.bound ∧ s.signedNorm ≤ t.error ∧ t.gram ≤ s.gram
instance (t : RawMarkTile) (s : SecondaryReceipt) (w : OddMeshWitness) (r : BandRow) (lo a : ℚ) :
    Decidable (t.check s w r lo a) := by unfold RawMarkTile.check; infer_instance

def oddMeshFee (r : BandRow) (w : OddMeshWitness) (k : ℕ) (ts : ℕ → RawMarkTile) : ℚ :=
  joinedFee k (fun i => (ts i).rate w r)
    (fun i => 1/(rawEdge r ts i*(r.tau*r.lo))^3) (fun i => (ts i).logRatio)

def OddMeshWitness.check (w : OddMeshWitness) (r : BandRow) (j : BlockJob)
    (lev cut fee : ℚ) (k : ℕ) (ts : ℕ → RawMarkTile) : Prop :=
  let L := r.tau*r.lo
  let z := r.curve*9*(r.U-1/3)
  r.hi=some w.top ∧ r.delta=0 ∧ 0 < L ∧ 0 < r.tau ∧ 0 ≤ j.block.lo ∧
    0 ≤ r.U-r.V ∧ r.V ≤ r.a ∧ 0 ≤ z ∧ z ≤ w.curve ∧ 0 < r.a ∧
    min cut (lev/3) ≤ (ts k).hi ∧ 0 < w.minWidth ∧
    0 ≤ 1/(2*r.tau)-j.block.hi ∧ w.logWidth ≤ (1/(2*r.tau)-j.block.hi)*L ∧
    (w.minWidth:ℚ) ≤ 2*(expPoint 16 w.logWidth).lo ∧ oddMeshFee r w k ts ≤ fee
instance (w : OddMeshWitness) (r : BandRow) (j : BlockJob) (lev cut fee : ℚ)
    (k : ℕ) (ts : ℕ → RawMarkTile) : Decidable (w.check r j lev cut fee k ts) := by
  unfold OddMeshWitness.check; infer_instance

def RawSupportBudget (t : RawMarkTile) (q : ℕ) : Prop :=
  ∃ S : Finset ℕ, divClosed S ∧ (∀ d ∈ S, ∀ p ∈ d.primeFactors, (p:ℝ)<q) ∧
    (0 < (t.gram:ℝ) ∧ (t.gram:ℝ) ≤ gram S) ∧
    (∑ m ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) m|) ≤ (t.error:ℝ)

theorem oddMeshUsing (h : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (w : OddMeshWitness) (r : BandRow) (j : BlockJob) (lev cut fee : ℚ) (k : ℕ) (ts : ℕ → RawMarkTile)
    (ck : w.check r j lev cut fee k ts)
    (bins : ∀ i ≤ k, (ts i).geometry w r (rawEdge r ts i))
    (square : ∀ i ≤ k, ∀ q : ℕ, Real.exp ((j.block.lo*(r.tau*r.lo):ℚ):ℝ) ≤ q →
      RawSupportBudget (ts i) q) : OddPairRate r j lev cut fee := by
  intro n hn hc q hq hl
  obtain ⟨top,hard,Lp,tau,qlo,W0,V,z0,zC,a0,last,wp,g0,g1,g2,budget⟩ := ck
  let K := r.kernel n
  let ell := (r.tau:ℝ)*logX n
  let L := r.tau*r.lo
  let U := r.tau*w.top
  let H := 2*(n:ℝ)/q
  let stop := r.cut n (min cut (lev/3))
  let P := oddMarkedPrimes K stop
  let x (p : ℕ) := Real.log p/ell
  let e := rawEdge r ts
  have cast {a b : ℚ} (c : a≤b) : (a:ℝ)≤b := Rat.cast_le.mpr c
  have lb : (L:ℝ) ≤ ell := by
    simpa [L,ell] using (mul_le_mul_of_nonneg_left hc.1 (Rat.cast_nonneg.mpr tau.le))
  have ub : ell ≤ (U:ℝ) := by
    simpa [U,ell] using (mul_le_mul_of_nonneg_left (hc.2 _ top) (Rat.cast_nonneg.mpr tau.le))
  have ep := (Rat.cast_pos.mpr Lp : 0 < (L:ℝ)).trans_le lb
  have Hn : 0 ≤ H := by dsimp [H]; positivity
  have ec (a : ℚ) : r.cut n a = Real.exp ((a:ℝ)*ell) := by
    change Real.exp ell ^ (a:ℝ) = _; rw [← Real.exp_mul,mul_comm]
  obtain ⟨qlim,prq⟩ := Nat.mem_primesBelow.mp hq
  have qp : 0 < (q:ℝ) := by exact_mod_cast prq.pos
  have right := ((Real.log_lt_iff_lt_exp qp).mpr ((Nat.lt_ceil.mp qlim).trans_eq (ec _))).le
  have gt := (Real.le_log_iff_exp_le qp).mpr ((ec _).symm.le.trans hl)
  have wide := slabWidth r.tau j.block.hi L w.logWidth w.minWidth n q ell
    ⟨tau,g0,g1,g2⟩ hn prq.pos lb rfl right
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
  have norms (i : ℕ) (hi : i≤k) : 0 ≤ ((ts i).error:ℝ) := by
    obtain ⟨_,_,_,_,_,_,_,_,ne⟩ := bins i hi
    exact Rat.cast_nonneg.mpr ne
  have rateNonneg (i : ℕ) (hi : i≤k) : 0 ≤ ((ts i).rate w r:ℝ) := by
    obtain ⟨_,_,_,_,peak,_,_,cert,err⟩ := bins i hi
    have up : 0 ≤ U := Rat.cast_nonneg.mp (ep.le.trans ub)
    exact Rat.cast_nonneg.mpr (mul_nonneg up (mul_nonneg peak
      (add_nonneg (one_div_nonneg.mpr cert.le)
        (div_nonneg (mul_nonneg (Nat.cast_nonneg _) err) (Nat.cast_nonneg _)))))
  have summed := joinedPrimeBands h k P x
    (fun p => K.w p*quotientTotal r n (q*p) (fun b => siftIndicator b q))
    e (fun i => (ts i).rate w r) (fun i => 1/(e i*L)^3) (fun i => (ts i).logRatio)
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
      obtain ⟨ap,ab,_,_,_,lo,_,_,_⟩ := bins i ik
      have l := cast lo
      rw [Rat.cast_div] at l
      exact ⟨rateNonneg i ik,(Real.log_le_iff_le_exp (div_pos (Rat.cast_pos.mpr (ap.trans_le ab))
        (Rat.cast_pos.mpr ap))).mpr (l.trans (expPoint_sound 12 _).1)⟩) (by
      intro i hi
      have ik := Nat.le_of_lt_succ (mem_range.mp hi)
      let t := ts i
      let Z := betweenMarks P x (e i) t.hi
      obtain ⟨ap,ab,_,_,peak,_,maxP,_,_⟩ := bins i ik
      have cq : Real.exp ((j.block.lo*(r.tau*r.lo):ℚ):ℝ) ≤ q := by
        push_cast
        simpa only [L,Rat.cast_mul] using
          ((Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left lb (Rat.cast_nonneg.mpr qlo)).trans gt)).trans_eq (Real.exp_log qp))
      obtain ⟨support,cls,cutoff,gram,norm⟩ := square i ik q cq
      have cap := (expPoint_sound 16 (t.hi*U)).2.trans (cast maxP)
      rw [Rat.cast_mul,Rat.cast_natCast] at cap
      have maxPrime := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ub
        (Rat.cast_nonneg.mpr (ap.le.trans ab)))).trans cap
      have pband (p : ℕ) (pp : p∈Z) : p.Prime ∧ Real.exp ((e i:ℝ)*ell)≤p ∧ (p:ℝ)<Real.exp (t.hi*ell) := by
        obtain ⟨ins,l,u⟩ := mem_filter.mp pp
        have pr := (cover p ins).1
        have zp : 0 < (p:ℝ) := by exact_mod_cast pr.pos
        exact ⟨pr,(Real.le_log_iff_exp_le zp).mp ((le_div_iff₀ ep).mp l),
          (Real.log_lt_iff_lt_exp zp).mp ((div_lt_iff₀ ep).mp u)⟩
      have price (p : ℕ) (pp : p∈Z) : 0 < p ∧ (p:ℝ) ≤ t.maxPrime ∧ 0 ≤ K.w p ∧ K.w p ≤ t.peak w r := by
        obtain ⟨ins,l,u⟩ := mem_filter.mp pp
        obtain ⟨pr,minX,_⟩ := cover p ins
        have c1 := cast z0
        have c2 := cast zC
        have t0 := cast W0
        push_cast at c1 c2 t0
        have xp := (Rat.cast_pos.mpr a0).le.trans minX
        refine ⟨pr.pos,(pband p pp).2.2.le.trans maxPrime,?_,?_⟩
        · unfold Skeleton.Greaves.w; rw [logD]
          exact le_min t0 (le_min (sub_nonneg.mpr ((cast V).trans minX)) (mul_nonneg c1 (sq_nonneg _)))
        · unfold RawMarkTile.peak; push_cast; unfold Skeleton.Greaves.w; rw [logD]
          apply le_min
          · exact ((min_le_right _ _).trans (min_le_right _ _)).trans
              (mul_le_mul c2 (pow_le_pow_left₀ xp u.le 2) (sq_nonneg _) (c1.trans c2))
          · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (sub_le_sub_right u.le _)
      have paid := stripHarmonic sq r n q support Z K.w t.maxPrime (t.peak w r) t.gram t.error
        w.minWidth hn prq.pos hard cls cutoff ⟨by exact_mod_cast wp,wide⟩ gram ⟨norms i ik,norm⟩ price
      have sumCap := harmonicSubset Z _ _ (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (cast ab) ep.le)) pband
      let W := (t.peak w r:ℝ)*(1/(t.gram:ℝ)+(t.maxPrime:ℝ)*t.error/w.minWidth)
      have amp := (Rat.cast_nonneg.mpr peak : 0 ≤ (t.peak w r:ℝ))
      have nr := norms i ik
      have gp := gram.1
      have wn : 0 ≤ W := by dsimp [W]; positivity
      have total := (sum_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))).trans sumCap
      have grow := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ub wn)
        (div_nonneg Hn ep.le)) total
      apply paid.trans ((mul_le_mul_of_nonneg_left sumCap (mul_nonneg Hn wn)).trans ?_)
      let mass := LegendreInputs.Hleft (Real.exp (t.hi*ell))-LegendreInputs.Hleft (Real.exp (e i*ell))
      have rateEq : (t.rate w r:ℝ) = (U:ℝ)*W := by
        simp only [RawMarkTile.rate,U,W,Rat.cast_mul,Rat.cast_add,Rat.cast_div,
          Rat.cast_one,Rat.cast_natCast]
      change H*W*mass ≤ (H/ell)*((t.rate w r:ℝ)*mass)
      rw [rateEq]
      calc
        _ = ((H/ell)*(ell*W))*mass := by field_simp [ep.ne']
        _ ≤ ((H/ell)*((U:ℝ)*W))*mass := grow
        _ = _ := by ring)
  rw [oddMarks_eq_pairs r n q prq.pos stop]
  apply summed.trans
  have unit : r.unitMass n=(2*n)/ell := by unfold BandRow.unitMass; rw [hard]; simp [ell]
  rw [unit]
  calc
    _ = (H/ell)*(oddMeshFee r w k ts:ℝ) := rfl
    _ ≤ (H/ell)*(fee:ℝ) := mul_le_mul_of_nonneg_left (cast budget) (div_nonneg Hn ep.le)
    _ = _ := by dsimp [H]; ring

#print axioms oddMeshUsing

theorem oddMeshPair (h : LegendreInputs.PrimeEstimates) (sq : SelbergAPI) (signed : LargeSignedZero)
    (w : OddMeshWitness) (r : BandRow) (j : BlockJob) (lev cut fee : ℚ) (k : ℕ) (ts : ℕ → RawMarkTile)
    (supports : ℕ → SecondaryReceipt)
    (ck : w.check r j lev cut fee k ts)
    (bins : ∀ i ≤ k, (ts i).check (supports i) w r j.block.lo (rawEdge r ts i)) : OddPairRate r j lev cut fee := by
  apply oddMeshUsing h sq w r j lev cut fee k ts ck (fun i hi => (bins i hi).1)
  intro i hi q bound
  let t := ts i
  obtain ⟨geo,lim,checked,big,price,den⟩ := bins i hi
  obtain ⟨_,_,_,_,_,_,_,gp,_⟩ := geo
  have cut := (Real.exp_le_exp.mpr ((Rat.cast_le (K := ℝ)).mpr lim)).trans bound
  obtain ⟨closed,cutoff,gram,fee⟩ := secondarySignedReceipt h sq signed (supports i) checked q cut big
  exact ⟨_,closed,cutoff,⟨Rat.cast_pos.mpr gp,(Rat.cast_le.mpr den).trans gram.2⟩,fee.trans (Rat.cast_le.mpr price)⟩

#print axioms oddMeshPair
end
end LegendreP2.Proofs.H28

/-! S7 §IV. Use one moderate, exactly certified secondary radius with
the joined marked-prime coefficients. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 LegendreP2.Interval Finset
noncomputable section

theorem oddFixedPair (h : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (w : OddMeshWitness) (r : BandRow) (j : BlockJob) (lev cut fee : ℚ) (k : ℕ) (ts : ℕ → RawMarkTile)
    (N : ℕ) (G M : ℚ) (large : 1<N)
    (price : let S := gramSupport N N
      (G:ℝ) ≤ gram S ∧ (∑ d ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) d|) ≤ (M:ℝ)^2)
    (size : (N:ℚ) ≤ (expPoint 16 (j.block.lo*(r.tau*r.lo))).lo)
    (ck : w.check r j lev cut fee k ts)
    (bins : ∀ i ≤ k, (ts i).geometry w r (rawEdge r ts i) ∧ (ts i).gram ≤ G ∧ M^2 ≤ (ts i).error) :
    OddPairRate r j lev cut fee := by
  apply oddMeshUsing h sq w r j lev cut fee k ts ck (fun i hi => (bins i hi).1)
  intro i hi q domain
  obtain ⟨geo,gl,eg⟩ := bins i hi
  obtain ⟨_,_,_,_,_,_,_,gp,_⟩ := geo
  have lower := ((Rat.cast_le (K := ℝ)).mpr size).trans (expPoint_sound 16 _).1
  rw [Rat.cast_natCast] at lower
  have nq := lower.trans domain
  exact ⟨gramSupport N N,fixedSupport_closed N large,
    fun d hd p hp => ((mem_filter.mp hd).2.2.2 p hp).trans_le nq,
    ⟨Rat.cast_pos.mpr gp,(Rat.cast_le.mpr gl).trans price.1⟩,
    price.2.trans (by exact_mod_cast eg)⟩

#print axioms oddFixedPair
end
end LegendreP2.Proofs.H28
