import LegendreP2.Proofs.G28.Restricted54
import LegendreP2.Proofs.G28.ResidualCap
import LegendreP2.Proofs.G28.SquarePrice
import LegendreP2.Proofs.G28.TightData

/-! S7-00 block 54. The actual singleton left by the primary square costs
at most 39 / 10^6 per quotient. Its Buchstab cap fits every frozen height. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton Finset
noncomputable section

private abbrev g54 : ℚ := 7107/1000000
private def cellOK (s : AbelStep) := decide
  ((31/100:ℚ) ≤ s.lo ∧ s.hi ≤ 324/1000 ∧ 0.007 ≤ s.height ∧
    5/8 ≤ tightRow.U-s.hi ∧ tightRow.U-s.lo ≤ (rad54+g54)*(s.height-0.007))

private theorem checked54 : tightBlock054.block.steps.all cellOK = true := by decide +kernel

theorem markedCoeff_lower {R C ell rad gain d A : ℝ} {p : ℕ} (h : type_of% full_gram)
    (hp : p.Prime) (hR : 1 < R) (hr : Real.log R = rad*ell)
    (he : 176 ≤ ell) (vs : rad*ell ≤ 68) (positive : 0 < rad+gain)
    (slope : rad+gain ≤ A) (shift : 1.481 ≤ (gain+d)*ell) (smallShift : d ≤ 0.07)
    (hG : (rad+gain)*ell ≤ gram (gramSupport R C))
    (hmem : p ∈ gramSupport R C) (hz : 0.07*ell ≤ Real.log p) :
    Real.log p/ell - d ≤ A*(1+selbergCoeff (gramSupport R C) p) := by
  let w := selbergCoeff (gramSupport R C) p
  have pr : (0:ℝ)<p := by exact_mod_cast hp.pos
  have pR : (p:ℝ)<R := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hmem).1)
  have big : (100001:ℝ) ≤ p :=
    ((by interval_cert 28 16 : (100001:ℝ)<Real.exp 12).le.trans
      (Real.exp_le_exp.mpr (by linarith only [he,hz]))).trans_eq (Real.exp_log pr)
  have one : (p:ℝ)/(p-1) ≤ 1.00001 := by rw [div_le_iff₀ (by linarith : 0<(p:ℝ)-1)]; linarith
  have small := (h (R/p) ((one_le_div pr).mpr pR.le)).2.1
  rw [Real.log_div (zero_lt_one.trans hR).ne' pr.ne', hr] at small
  have b := (mul_le_mul_of_nonneg_left hG (abs_nonneg w)).trans
    ((primeCoeff_gram R C p hp hR).trans (mul_le_mul one small
      (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)))
  have epos : 0 < ell := by linarith
  have den : 0 < (rad+gain)*ell := mul_pos positive epos
  have negbound := mul_le_mul_of_nonneg_right (neg_le_abs w) den.le
  have bound : Real.log p - d*ell ≤ (rad+gain)*(1+w)*ell := by
    nlinarith only [negbound,b,vs,hz,he,shift]
  have base : Real.log p/ell-d ≤ (rad+gain)*(1+w) := by
    rw [sub_le_iff_le_add, div_le_iff₀ epos]; nlinarith only [bound]
  have nn : 0 ≤ 1+w := nonneg_of_mul_nonneg_right
    ((sub_nonneg.mpr (smallShift.trans ((le_div_iff₀ epos).mpr hz))).trans base) positive
  exact base.trans (mul_le_mul_of_nonneg_right slope nn)

private theorem residual54 {x y : ℝ} (hx : 0.07 ≤ x)
    (hy : x-0.001309 ≤ 0.329865*y) :
    5.539*x^2-(5/8)*y^2 ≤ 0.000039 := by
  have sq := pow_le_pow_left₀ (by linarith only [hx] : 0 ≤ x-0.001309) hy 2
  have down : 0 ≤ (x-0.07)*(x-0.07) := mul_self_nonneg _
  nlinarith only [sq, down, hx]

theorem tightSquare54_tariff (h : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (s : AbelStep) (hs : s ∈ tightBlock054.block.steps) :
    SquareTariff tightRow s rad54 cut54 := by
  obtain ⟨hl, hh, hh0, hC, hfee⟩ := of_decide_eq_true (List.all_eq_true.mp checked54 _ hs)
  have castle (a b : ℚ) (hab : a ≤ b) : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hl' := castle _ _ hl
  have hh' := castle _ _ hh
  have hh0' := castle _ _ hh0
  have hC' := castle _ _ hC
  have hfee' := castle _ _ hfee
  push_cast only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofScientific,Rat.cast_mul,Rat.cast_add,Rat.cast_sub] at hl' hh' hh0' hC' hfee'
  intro n hn hc q hq hleft
  let k := tightRow.kernel n
  let ell := (tightRow.tau:ℝ)*logX n
  let tq := Real.log q/ell
  let R := tightRow.cut n rad54
  let C := tightRow.cut n cut54
  let S := gramSupport R C
  have eform : ell = (13/25)*logX n := by
    dsimp [ell]; rw [show tightRow.tau = 13/25 by decide +kernel]; push_cast; rfl
  have lo : 339 ≤ logX n := by exact_mod_cast hc.1
  have hi : logX n ≤ 340 := by exact_mod_cast hc.2 340 (by decide +kernel)
  have ep : 0 < ell := by linarith only [lo,eform]
  have hD : 1 < k.D := Real.one_lt_exp_iff.mpr ep
  have logD : Real.log k.D = ell := Real.log_exp _
  have lc (u : ℚ) : Real.log (tightRow.cut n u) = (u:ℝ)*ell :=
    (Real.log_rpow (zero_lt_one.trans hD) _).trans (by rw [logD])
  have ec (u : ℚ) : Real.exp ((u:ℝ)*ell) = tightRow.cut n u := by
    rw [← lc]; exact Real.exp_log (Real.rpow_pos_of_pos (zero_lt_one.trans hD) _)
  have hG : ((rad54:ℝ)+g54)*ell ≤ gram S := by
    have H := tight54_slope h sq ell (by linarith only [lo,eform]) (by linarith only [hi,eform])
    simpa only [ec] using H
  have Gp : 0 < gram S := (mul_pos (by positivity : (0:ℝ)<rad54+g54) ep).trans_le hG
  obtain ⟨hqhi, hpq⟩ := Nat.mem_primesBelow.mp hq
  have qp : 0 < (q:ℝ) := by exact_mod_cast hpq.pos
  have ql : (s.lo:ℝ) ≤ tq := by
    apply (le_div_iff₀ ep).mpr
    rw [← lc]; exact Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hD) _) hleft
  have qu : tq ≤ (s.hi:ℝ) := by
    apply (div_le_iff₀ ep).mpr
    rw [← lc]; exact (Real.log_lt_log qp (Nat.lt_ceil.mp hqhi)).le
  have hUK : 5.53 ≤ 9*(k.U-1/3) ∧ 9*(k.U-1/3) ≤ 5.539 := by
    have H : 5.53 ≤ 9*(tightRow.U-1/3) ∧ 9*(tightRow.U-1/3) ≤ 5.539 := by decide +kernel
    have l := castle _ _ H.1
    have r := castle _ _ H.2
    push_cast at l r
    exact ⟨l,r⟩
  have hV : 0 ≤ k.V := by change 0 ≤ (tightRow.V:ℝ); exact_mod_cast (by decide +kernel : 0 ≤ tightRow.V)
  have curve : k.curve = 1 := by
    change (tightRow.curve:ℝ) = 1; rw [show tightRow.curve = 1 by decide +kernel, Rat.cast_one]
  have wq : k.W-k.w q = (tightRow.U:ℝ)-tq := by
    have co : 1 ≤ 9*(k.U-1/3)*tq := by
      nlinarith only [mul_le_mul hUK.1 (hl'.trans ql) (by norm_num) (by linarith only [hUK.1])]
    unfold Skeleton.Greaves.w
    rw [logD,curve,one_mul]
    change k.U-k.V-min k.W (min (tq-k.V) (9*(k.U-1/3)*tq^2)) = k.U-tq
    rw [min_eq_left (a := tq-k.V), min_eq_right]
    · ring
    · change tq-k.V ≤ k.U-k.V
      change 5/8 ≤ k.U-(s.hi:ℝ) at hC'
      linarith
    · nlinarith only [hV,mul_le_mul_of_nonneg_right co (by linarith only [hl',ql] : 0 ≤ tq)]
  have hz : Real.log k.z = 0.07*ell := by
    change Real.log (tightRow.cut n tightRow.a) = _
    rw [lc, show tightRow.a = 0.07 by decide +kernel]; push_cast; rfl
  have rem := quotientTotal_le_hardCap sq.residue tightRow n q (remainingMarks k q S)
    0.000039 (by norm_num) hn hpq.pos (by decide +kernel) (by
      intro b hb
      apply remainingMarks_le_cap _ _ _ _ hb _ (by norm_num)
      intro p hp
      obtain ⟨hm, hzp, hpc⟩ := mem_filter.mp hp
      have prime := Nat.prime_of_mem_primeFactors hm
      by_cases ps : p ∈ S
      · rw [if_pos ps,wq]
        let x := Real.log p/ell
        let y := 1+selbergCoeff S p
        have hz' := hz ▸ Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hD) _) hzp
        have ellHi : ell ≤ 177 := by linarith only [hi,eform]
        have ellLo : 176 ≤ ell := by linarith only [lo,eform]
        have radHi : (rad54:ℝ) ≤ 0.33 := by norm_num [rad54]
        have hdisc := markedCoeff_lower (d := 0.001309) (A := 0.329865) sq.full prime
          (Real.one_lt_rpow hD (by norm_num [rad54])) (lc rad54) ellLo
          ((mul_le_mul radHi ellHi ep.le (by norm_num)).trans (by norm_num))
          (by positivity) (by norm_num [rad54,g54])
          (by norm_num [g54]; linarith only [ellLo]) (by norm_num) hG ps hz'
        have cap := residual54 ((le_div_iff₀ ep).mpr hz') hdisc
        have kw : k.w p ≤ 5.539*x^2 := by
          apply ((min_le_right _ _).trans (min_le_right _ _)).trans
          rw [curve,one_mul,logD]
          exact mul_le_mul_of_nonneg_right hUK.2 (sq_nonneg _)
        have lower : 5/8 ≤ (tightRow.U:ℝ)-tq := by linarith only [hC',qu]
        exact (sub_le_sub kw (mul_le_mul_of_nonneg_right lower (sq_nonneg y))).trans cap
      · rw [if_neg ps,add_zero,one_pow,mul_one]
        have bal : 1=k.U+2*k.V := by
          change 1=(tightRow.U:ℝ)+2*(tightRow.V:ℝ)
          exact_mod_cast (by decide +kernel : 1=tightRow.U+2*tightRow.V)
        have two := twice_mark_weight_le k hD bal p q prime.pos hpq.pos hzp hpc
        linarith only [two, (sub_nonneg.mpr (min_le_left _ _) : 0 ≤ k.W-k.w q)])
  let X := 2*(n:ℝ)/q
  have nr : 0 < (n:ℝ) := by exact_mod_cast hn
  have Xp : 0 ≤ X := by dsimp [X]; positivity
  have logn : logX n = 2*Real.log n := by simp [logX,Real.log_pow]
  have qlog : Real.log q ≤ 0.324*ell :=
    (div_le_iff₀ ep).mp (by linarith only [qu,hh'])
  have qtiny : 100 ≤ (n:ℝ)/q := by
    rw [← Real.exp_log nr, ← Real.exp_log qp, ← Real.exp_sub]
    exact (by interval_cert 12 8 : (100:ℝ)<Real.exp 5).le.trans
      (Real.exp_le_exp.mpr (by linarith only [qlog,logn,hi,lo,eform]))
  have qcount : X+1 ≤ X*1.005 := by
    rw [show X=2*((n:ℝ)/q) by dsimp [X]; ring]
    linarith only [qtiny]
  have re : quotientTotal tightRow n q (remainingMarks k q S) ≤ X*(0.007/ell) :=
    rem.trans ((mul_le_mul_of_nonneg_left qcount (by norm_num)).trans (by
      rw [show 0.000039*(X*1.005) = X*(0.000039*1.005) by ring]
      apply mul_le_mul_of_nonneg_left _ Xp
      rw [le_div_iff₀ ep]; linarith only [eform,hi]))
  have main : ((tightRow.U:ℝ)-tq)/gram S ≤ ((s.height:ℝ)-0.007)/ell := by
    apply (div_le_div_iff₀ Gp ep).mpr
    have H := mul_le_mul_of_nonneg_right hG (sub_nonneg.mpr hh0')
    nlinarith only [H, mul_le_mul_of_nonneg_right (sub_le_sub_left ql (tightRow.U:ℝ)) ep.le,
      mul_le_mul_of_nonneg_right hfee' ep.le]
  change (k.W-k.w q)*(((1-(tightRow.delta:ℝ))*(2*n)/q)*(1/gram S))+
    quotientTotal tightRow n q (remainingMarks k q S) ≤ tightRow.unitMass n*s.height/q
  rw [wq, BandRow.unitMass, show tightRow.delta = 0 by decide +kernel]
  simp only [Rat.cast_zero,sub_zero,one_mul]
  calc
    _ = X*(((tightRow.U:ℝ)-tq)/gram S) + quotientTotal tightRow n q (remainingMarks k q S) := by
      dsimp [X]; ring
    _ ≤ X*(((s.height:ℝ)-0.007)/ell)+X*(0.007/ell) := add_le_add
      (mul_le_mul_of_nonneg_left main Xp) re
    _ = _ := by dsimp [X,ell]; ring

#print axioms tightSquare54_tariff

/-- Block 54 in the original frozen plan, including its original radius,
cut and full signed share. -/
theorem tightSquare54_index (h : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (i : Fin tightPlan.jobs.length) (hi : i.val=54) (rad cut : ℚ)
    (hm : tightPlan.jobs[i].model = .square rad cut 1)
    (s : AbelStep) (hs : s ∈ tightPlan.jobs[i].block.steps) :
    SquareTariff tightRow s rad cut := by
  obtain ⟨i,hlen⟩ := i
  change i = 54 at hi
  subst i
  change OuterKernel.square rad54 cut54 1 = .square rad cut 1 at hm
  cases hm
  exact tightSquare54_tariff h sq s hs

#print axioms tightSquare54_index
end
end LegendreP2.Proofs.G28
