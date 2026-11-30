import LegendreP2.Proofs.G28.TightSquare54
import LegendreP2.Proofs.G28.Restricted53
import LegendreP2.Proofs.G28.PairBudget

/-! S7-00 block 53. For each actual remaining prime p apply a fixed
secondary square of radius 10^11 to the sifted quotient m/(q*p).
The absolute lattice price fits the row uniformly because the quotient
interval has width at least 10^49 while there are at most 10^24 marks. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton Finset
noncomputable section

private abbrev gain : ℚ := 0.005889
private def cellOK (s : AbelStep) := decide
  ((0.3:ℚ) ≤ s.lo ∧ s.hi ≤ 0.313 ∧ 0.01 ≤ s.height ∧ 0.636 ≤ tightRow.U-s.hi ∧
    tightRow.U-s.lo ≤ (rad53+gain)*(s.height-0.01))
private theorem check53 : tightBlock053.block.steps.all cellOK = true := by decide +kernel

private theorem residual53 {x y : ℝ} (hx : 0.07 ≤ x)
    (hy : x-0.002526 ≤ 0.332242*y) :
    5.539*x^2-0.636*y^2 ≤ 0.00092 := by
  have sq := pow_le_pow_left₀ (by linarith only [hx] : 0 ≤ x-0.002526) hy 2
  nlinarith only [sq, sq_nonneg (x-0.07), hx]

theorem tightSquare53_tariff (h : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (valid : OnRow tightRow fun n => (tightRow.kernel n).Valid)
    (s : AbelStep) (hs : s ∈ tightBlock053.block.steps) :
    SquareTariff tightRow s rad53 cut53 := by
  obtain ⟨hl, hh, hheight, hC, hfee⟩ := of_decide_eq_true (List.all_eq_true.mp check53 _ hs)
  have castle (a b : ℚ) (hab : a ≤ b) : (a:ℝ) ≤ b := by exact_mod_cast hab
  have a0 := castle _ _ hl
  have a1 := castle _ _ hh
  have hs0 := castle _ _ hheight
  have hamp := castle _ _ hC
  have fee := castle _ _ hfee
  push_cast only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofScientific,Rat.cast_mul,Rat.cast_add,Rat.cast_sub] at a0 a1 hs0 hamp fee
  intro n hn hc q hq hleft
  let k := tightRow.kernel n
  let e := (tightRow.tau:ℝ)*logX n
  let t := Real.log q/e
  let Q := 2*(n:ℝ)/q
  let S := gramSupport (tightRow.cut n rad53) (tightRow.cut n cut53)
  let P := pairPrimes k q S
  have L : 339 ≤ logX n := by exact_mod_cast hc.1
  have U : logX n ≤ 340 := by exact_mod_cast hc.2 340 (by decide +kernel)
  have E : e=(13/25)*logX n := by
    dsimp [e]; rw [show tightRow.tau=13/25 by decide +kernel]; push_cast; rfl
  have e0 : 176 ≤ e := by linarith
  have e1 : e ≤ 177 := by linarith
  have ep : 0<e := by linarith
  have logD : Real.log k.D = e := Real.log_exp _
  have hd := (valid n hn hc).base
  have lc (u : ℚ) : Real.log (tightRow.cut n u) = (u:ℝ)*e :=
    (Real.log_rpow (zero_lt_one.trans hd) _).trans (by rw [logD])
  have ec (u : ℚ) : Real.exp ((u:ℝ)*e) = tightRow.cut n u :=
    (congrArg Real.exp (lc u).symm).trans (Real.exp_log (Real.rpow_pos_of_pos (zero_lt_one.trans hd) _))
  have hG : ((rad53:ℝ)+gain)*e ≤ gram S := by
    simpa only [ec] using tight53_slope h sq e (by linarith only [L,E]) (by linarith only [U,E])
  have Gpos := (mul_pos (by norm_num [rad53,gain] : (0:ℝ)<(rad53:ℝ)+gain) ep).trans_le hG
  obtain ⟨qceil,pq⟩ := Nat.mem_primesBelow.mp hq
  have qp : (0:ℝ)<q := by exact_mod_cast pq.pos
  have qlo : (s.lo:ℝ) ≤ t := (le_div_iff₀ ep).mpr ((lc s.lo) ▸
    Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hd) _) hleft)
  have qhi : t ≤ (s.hi:ℝ) := (div_le_iff₀ ep).mpr ((lc s.hi) ▸
    (Real.log_lt_log qp (Nat.lt_ceil.mp qceil)).le)
  have cur : k.curve=1 := by change (tightRow.curve:ℝ)=1; norm_num [show tightRow.curve=1 by decide +kernel]
  have quadratic : 5.53 ≤ 9*(k.U-1/3) ∧ 9*(k.U-1/3) ≤ 5.539 := by
    have H : 5.53 ≤ 9*(tightRow.U-1/3) ∧ 9*(tightRow.U-1/3) ≤ 5.539 := by decide +kernel
    have l := castle _ _ H.1
    have r := castle _ _ H.2
    push_cast at l r
    exact ⟨l,r⟩
  have cv : 0 ≤ k.V := by change 0 ≤ (tightRow.V:ℝ); exact_mod_cast (by decide +kernel : 0 ≤ tightRow.V)
  have ct : 0.3 ≤ t := a0.trans qlo
  have wq : k.W-k.w q=(tightRow.U:ℝ)-t := by
    have co : 1 ≤ 9*(k.U-1/3)*t := (mul_le_mul quadratic.1 ct (by norm_num)
      (by linarith only [quadratic.1])).trans' (by norm_num)
    unfold Skeleton.Greaves.w
    rw [logD,cur,one_mul]
    change k.U-k.V-min k.W (min (t-k.V) (9*(k.U-1/3)*t^2)) = k.U-t
    rw [min_eq_left (a := t-k.V), min_eq_right]
    · ring
    · change t-k.V ≤ k.U-k.V
      change 0.636 ≤ k.U-(s.hi:ℝ) at hamp
      linarith only [qhi,hamp]
    · nlinarith only [cv,mul_le_mul_of_nonneg_right co (by linarith only [ct] : 0 ≤ t)]
  have zlog : Real.log k.z = 0.07*e := by
    change Real.log (tightRow.cut n tightRow.a) = _
    rw [lc,show tightRow.a=0.07 by decide +kernel]; push_cast; rfl
  have support (p : ℕ) (hp : p∈P) : p.Prime ∧ k.z≤p ∧ p∈S :=
    ⟨(mem_filter.mp hp).2.1,(mem_filter.mp hp).2.2.1,(mem_filter.mp hp).1⟩
  have rates := markedRange53 h e P e0 e1 (by
    intro p pp
    obtain ⟨pr,zp,ps⟩ := support p pp
    have cutP := (mem_filter.mp ps).2.2.2 p (pr.mem_primeFactors_self)
    have cn : (cut53:ℝ) ≤ 0.302 := by norm_num [cut53]
    refine ⟨pr, ?_, ?_⟩
    · rwa [← zlog, Real.exp_log (show 0 < k.z from Real.rpow_pos_of_pos (zero_lt_one.trans hd) _)]
    · rw [← ec cut53] at cutP
      exact cutP.trans_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right cn ep.le)))
  have qbig : 10^11 ≤ q := by
    have ll := (le_div_iff₀ ep).mp ct
    have large := (by interval_cert 56 32 : (10:ℝ)^11 < Real.exp 50).le.trans
      ((Real.exp_le_exp.mpr (by linarith only [e0,ll])).trans_eq (Real.exp_log qp))
    exact_mod_cast large
  have mono := remainingMarks_pair_budget sq tightRow n q (10^11) S 25 0.00092 (valid n hn hc) hn pq.pos
    (by decide +kernel) (by decide) qbig (by norm_num)
    (by rw [Nat.cast_pow, Nat.cast_ofNat]; apply (Real.le_log_iff_exp_le (by positivity)).mpr
        exact (by interval_cert 56 32 : Real.exp 25 < (10:ℝ)^11).le)
    (by norm_num) (by
      intro p pp
      obtain ⟨pr,zp,ps⟩ := support p pp
      have hz := zlog ▸ Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hd) _) zp
      have radHi : (rad53:ℝ) ≤ 0.33 := by norm_num [rad53]
      have disc := markedCoeff_lower (d := 0.002526) (A := 0.332242) sq.full pr
        (Real.one_lt_rpow hd (by norm_num [rad53])) (lc rad53) e0
        ((mul_le_mul radHi e1 ep.le (by norm_num)).trans (by norm_num)) (by positivity)
        (by norm_num [rad53,gain]) (by norm_num [gain]; linarith only [e0]) (by norm_num) hG ps hz
      have cap := residual53 ((le_div_iff₀ ep).mpr hz) disc
      unfold pairWeight
      apply max_le (by norm_num)
      rw [wq]
      have kw : k.w p ≤ 5.539*(Real.log p/e)^2 := by
        apply ((min_le_right _ _).trans (min_le_right _ _)).trans
        rw [cur,one_mul,logD]
        exact mul_le_mul_of_nonneg_right quadratic.2 (sq_nonneg _)
      have a : 0.636 ≤ (tightRow.U:ℝ)-t := by linarith only [hamp,qhi]
      exact (sub_le_sub kw (mul_le_mul_of_nonneg_right a (sq_nonneg (1+selbergCoeff S p)))).trans cap)
  have Qpos : 0≤Q := by dsimp [Q]; positivity
  have wide : (10:ℝ)^49 ≤ Q := by
    have nr : (0:ℝ)<n := by exact_mod_cast hn
    have ln : logX n = 2*Real.log n := by simp [logX,Real.log_pow]
    have lq := (div_le_iff₀ ep).mp (qhi.trans a1)
    have lx : 114 ≤ Real.log n-Real.log q := by linarith only [lq,ln,E,L,U]
    have large := (by interval_cert 72 40 : (10:ℝ)^49 < Real.exp 114).le.trans (Real.exp_le_exp.mpr lx)
    rw [Real.exp_sub,Real.exp_log nr,Real.exp_log qp] at large
    rw [show Q=2*((n:ℝ)/q) by dsimp [Q]; ring]
    linarith only [large, div_nonneg nr.le qp.le]
  have cnt : (P.card:ℝ) ≤ (10:ℝ)^24 := by exact_mod_cast rates.2
  have error : P.card*((10^11:ℕ):ℝ)^2 ≤ Q*0.001 := by
    push_cast
    nlinarith only [cnt,wide]
  have rem : quotientTotal tightRow n q (remainingMarks k q S) ≤ Q*(0.01/e) := by
    apply mono.trans
    change 0.00092*(Q/25*(∑ p ∈ P, (p:ℝ)⁻¹) + _) ≤ _
    have a := mul_le_mul_of_nonneg_left rates.1 (by positivity : 0 ≤ Q/25)
    calc
      _ ≤ 0.00092*(Q/25*1.51+Q*0.001) :=
        mul_le_mul_of_nonneg_left (add_le_add a error) (by norm_num)
      _ = Q*(0.00092*(1.51/25+0.001)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [le_div_iff₀ ep]; linarith only [e1]) Qpos
  have main : ((tightRow.U:ℝ)-t)/gram S ≤ ((s.height:ℝ)-0.01)/e := by
    apply (div_le_div_iff₀ Gpos ep).mpr
    have g := mul_le_mul_of_nonneg_right hG (sub_nonneg.mpr hs0)
    nlinarith only [g,mul_le_mul_of_nonneg_right (sub_le_sub_left qlo (tightRow.U:ℝ)) ep.le,
      mul_le_mul_of_nonneg_right fee ep.le]
  change (k.W-k.w q)*(((1-(tightRow.delta:ℝ))*(2*n)/q)*(1/gram S))+
    quotientTotal tightRow n q (remainingMarks k q S) ≤ tightRow.unitMass n*s.height/q
  rw [wq,BandRow.unitMass,show tightRow.delta = 0 by decide +kernel]
  simp only [Rat.cast_zero,sub_zero,one_mul]
  calc
    _ = Q*(((tightRow.U:ℝ)-t)/gram S)+quotientTotal tightRow n q (remainingMarks k q S) := by
      dsimp [Q]; ring
    _ ≤ Q*(((s.height:ℝ)-0.01)/e)+Q*(0.01/e) := add_le_add (mul_le_mul_of_nonneg_left main Qpos) rem
    _ = _ := by dsimp [Q,e]; ring

theorem tightSquare53_index (h : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (valid : OnRow tightRow fun n => (tightRow.kernel n).Valid)
    (i : Fin tightPlan.jobs.length) (idx : i.val=53) (rad cut : ℚ)
    (model : tightPlan.jobs[i].model = .square rad cut 1) (s : AbelStep)
    (hs : s ∈ tightPlan.jobs[i].block.steps) : SquareTariff tightRow s rad cut := by
  obtain ⟨i,hlen⟩ := i
  change i=53 at idx
  subst i
  change OuterKernel.square rad53 cut53 1 = .square rad cut 1 at model
  cases model
  exact tightSquare53_tariff h sq valid s hs

#print axioms tightSquare53_index
end
end LegendreP2.Proofs.G28
