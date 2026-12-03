import LegendreP2.Proofs.G28.TightSquare54
import LegendreP2.Proofs.G28.FullGramSlab
import LegendreP2.Proofs.H28.PriceGram
import LegendreP2.Proofs.H28.Interfaces

/-! S5 ASSEMBLY §4. Discharge the individual marked terms on a full
square with two Mertens slabs, using the actual coefficient at each prime. -/
namespace ClosedCusp.SmoothFee
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 Finset
noncomputable section

private theorem insideDiscount {R ell rad gain : ℝ} {p : ℕ} (hp : p.Prime)
    (hR : 1 < R) (hr : Real.log R = rad*ell) (he : 117 ≤ ell) (vs : rad*ell ≤ 35)
    (spos : 0 < rad+gain) (shift : 1.51 ≤ (gain+0.002)*ell)
    (hg : (rad+gain)*ell ≤ gram (gramSupport R R)) (hm : p ∈ gramSupport R R)
    (hz : 0.068*ell ≤ Real.log p) :
    0.97*(Real.log p/ell) ≤ (rad+gain)*(1+selbergCoeff (gramSupport R R) p) := by
  let w := selbergCoeff (gramSupport R R) p
  have pr : (0:ℝ) < p := by exact_mod_cast hp.pos
  have pR : (p:ℝ) < R := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hm).1)
  have big : (2001:ℝ) ≤ p :=
    ((by interval_cert 28 16 : (2001:ℝ) < Real.exp (77/10)).le.trans
      (Real.exp_le_exp.mpr (by linarith only [he,hz]))).trans_eq (Real.exp_log pr)
  have pref : (p:ℝ)/(p-1) ≤ 1.0005 := by rw [div_le_iff₀ (by linarith : 0<(p:ℝ)-1)]; linarith
  have small := (G13.full_gram (R/p) ((one_le_div pr).mpr pR.le)).2.1
  rw [Real.log_div (zero_lt_one.trans hR).ne' pr.ne', hr] at small
  have bound := (mul_le_mul_of_nonneg_left hg (abs_nonneg w)).trans
    ((primeCoeff_gram R R p hp hR).trans (mul_le_mul pref small
      (sum_nonneg fun _ _ => by positivity) (by norm_num)))
  have ep : 0 < ell := by linarith
  have negbound := mul_le_mul_of_nonneg_right (neg_le_abs w) (mul_pos spos ep).le
  rw [← mul_div_assoc, div_le_iff₀ ep]
  nlinarith only [negbound,bound,vs,hz,he,shift]

structure FullFee where
  radius : ℚ
  gain : ℚ
  leftExp : ℚ
  midExp : ℚ

def FullFee.check (f : FullFee) (r : BandRow) (hi : ℚ) (ss : List AbelStep) : Bool :=
  let lo := r.tau*r.lo
  let top := r.tau*hi
  let mid := (lo+top)/2
  decide (r.hi = some hi ∧ (0 ≤ r.delta ∧ r.delta ≤ 1/2) ∧ 0 < r.tau ∧ 117 ≤ lo ∧ 0.068 ≤ r.a ∧
    0 < f.radius ∧ 0 ≤ f.gain ∧ f.radius*top ≤ 35 ∧ 1.51 ≤ (f.gain+0.002)*lo ∧
    gramSlabOK f.radius lo mid f.leftExp f.gain = true ∧
    gramSlabOK f.radius mid top f.midExp f.gain = true) &&
  ss.all (fun s => decide (squareCellOK r s f.radius f.radius = true ∧
    0 ≤ s.lo ∧ 0 ≤ s.height ∧ 0 ≤ r.U-s.hi ∧
    r.curve*9*(r.U-1/3)*(f.radius+f.gain)^2 ≤ (r.U-s.hi)*0.97^2 ∧
    oddAmplitude r s.lo ≤ s.height*(f.radius+f.gain)))

theorem fullFee_sound (r : BandRow) (j : BlockJob) (hi : ℚ) (f : FullFee)
    (hm : j.model = .square f.radius f.radius 1)
    (ok : f.check r hi j.block.steps = true)
    (valid : OnRow r fun n => (r.kernel n).Valid)
    (s : AbelStep) (hs : s ∈ j.block.steps) : PrimeHeightJob r j s := by
  simp only [FullFee.check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨rowHi,delta,tpos,elo,a0,rad0,g0,radCap,shift,sl,sm⟩,cells⟩ := ok
  obtain ⟨cell,left,hh,fl,disc,cap⟩ := of_decide_eq_true (List.all_eq_true.mp cells s hs)
  have hδ : 0 ≤ (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2 :=
    ⟨Rat.cast_nonneg.mpr delta.1, by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr delta.2⟩
  apply squareCell_price selberg r j s _ _ hm cell valid hδ
  intro n hn hc q hq hl
  let ell := (r.tau:ℝ)*logX n
  let k := r.kernel n
  let R := r.cut n f.radius
  let S := gramSupport R R
  let a := r.tau*r.lo
  let b := r.tau*hi
  let m := (a+b)/2
  have τ : (0:ℝ) < r.tau := by exact_mod_cast tpos
  have ha : (a:ℝ) ≤ ell := by simpa [a,ell] using mul_le_mul_of_nonneg_left hc.1 τ.le
  have hb : ell ≤ (b:ℝ) := by simpa [b,ell] using mul_le_mul_of_nonneg_left (hc.2 _ rowHi) τ.le
  have he : 117 ≤ ell := (show (117:ℝ) ≤ a by exact_mod_cast elo).trans ha
  have ep : 0 < ell := by linarith
  have rp : (0:ℝ) < f.radius := by exact_mod_cast rad0
  have gp : (0:ℝ) ≤ f.gain := by exact_mod_cast g0
  have spos := add_pos_of_pos_of_nonneg rp gp
  have hd : 1 < k.D := Real.one_lt_exp_iff.mpr ep
  have logD : Real.log k.D = ell := Real.log_exp _
  have cv (t : ℚ) : Real.log (r.cut n t) = (t:ℝ)*ell :=
    (Real.log_rpow (zero_lt_one.trans hd) _).trans (by rw [logD])
  have hR : 1 < R := Real.one_lt_rpow hd rp
  have gr : ((f.radius:ℝ)+f.gain)*ell ≤ gram S := by
    by_cases h : ell ≤ (m:ℝ)
    · exact gramSlab_lower G13.full_gram _ _ _ _ _ sl R ell hR (cv _) ha h
    · exact gramSlab_lower G13.full_gram _ _ _ _ _ sm R ell hR (cv _) (le_of_not_ge h) hb
  have hiRad := (mul_le_mul_of_nonneg_left hb rp.le).trans (show (f.radius:ℝ)*b ≤ 35 by exact_mod_cast radCap)
  have dshift : 1.51 ≤ ((f.gain:ℝ)+0.002)*ell := by
    apply le_trans _ (mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ (f.gain:ℝ)+0.002))
    simpa only [a,Rat.cast_mul,Rat.cast_add,Rat.cast_ofScientific] using
      (Rat.cast_le (K := ℝ)).mpr shift
  obtain ⟨qtop,prime⟩ := Nat.mem_primesBelow.mp hq
  have qp : (0:ℝ) < q := by exact_mod_cast prime.pos
  have qcap : Real.log q/ell ≤ (s.hi:ℝ) :=
    (div_le_iff₀ ep).mpr ((Real.log_lt_log qp (Nat.lt_ceil.mp qtop)).le.trans_eq (cv _))
  have qweight : k.w q ≤ Real.log q/ell - k.V := by
    rw [← logD]; exact (min_le_right _ _).trans (min_le_left _ _)
  have floor : (r.U:ℝ)-s.hi ≤ k.W-k.w q := by
    change k.U-(s.hi:ℝ) ≤ (k.U-k.V)-k.w q; linarith only [qweight,qcap]
  have fn : (0:ℝ) ≤ (r.U:ℝ)-s.hi := by exact_mod_cast fl
  have noMarks (v : ℕ) : remainingMarks k q S v = 0 := by
    unfold remainingMarks
    apply sum_eq_zero
    intro p hp
    obtain ⟨hfact,hz,hcut⟩ := mem_filter.mp hp
    have pp := Nat.prime_of_mem_primeFactors hfact
    have pay : k.w p ≤ (k.W-k.w q)*(1+(if p ∈ S then selbergCoeff S p else 0))^2 := by
      by_cases mem : p ∈ S
      · rw [if_pos mem]
        have px : 0.068*ell ≤ Real.log p := by
          have low : (0.068:ℝ) ≤ r.a := by
            simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr a0
          exact ((mul_le_mul_of_nonneg_right low ep.le).trans_eq (cv r.a).symm).trans
            (Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hd) _) hz)
        let x := Real.log p/ell
        have xn : 0 ≤ x := div_nonneg (by linarith only [px,ep]) ep.le
        have price := insideDiscount pp hR (cv _) he hiRad spos dshift gr mem px
        have bound : (r.curve:ℝ)*9*((r.U:ℝ)-1/3)*((f.radius:ℝ)+f.gain)^2 ≤
            ((r.U:ℝ)-s.hi)*0.97^2 := by
          simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_div,Rat.cast_one,
            Rat.cast_pow,Rat.cast_add,Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr disc
        have c := mul_le_mul_of_nonneg_right bound (sq_nonneg x)
        have d := mul_le_mul floor (pow_le_pow_left₀ (by positivity : 0 ≤ (0.97:ℝ)*x) price 2)
          (sq_nonneg _) (fn.trans floor)
        have w : k.w p ≤ (r.curve:ℝ)*9*((r.U:ℝ)-1/3)*x^2 := by
          change k.w p ≤ k.curve*9*(k.U-1/3)*(Real.log p/ell)^2
          rw [← logD]; exact (min_le_right _ _).trans (min_le_right _ _)
        apply w.trans
        apply le_of_mul_le_mul_left (a := ((f.radius:ℝ)+f.gain)^2) _ (sq_pos_of_pos spos)
        nlinarith only [c,d]
      · rw [if_neg mem,add_zero,one_pow,mul_one]
        have bal : 1 = k.U+2*k.V := by change 1 = (r.U:ℝ)+2*(r.V:ℝ); unfold BandRow.V; push_cast; ring
        have h := twice_mark_weight_le k hd bal p q pp.pos prime.pos hz hcut
        linarith only [h, fn.trans floor]
    rw [max_eq_left (sub_nonpos.mpr pay),zero_mul]
  have zero : quotientTotal r n q (remainingMarks k q S) = 0 := by simp [quotientTotal,weightedTotal,noMarks]
  change (k.W-k.w q)*(((1-(r.delta:ℝ))*(2*n)/q)*(1/gram S))+_ ≤ _
  rw [zero,add_zero,BandRow.unitMass]
  let H := (1-(r.delta:ℝ))*(2*(n:ℝ))
  change (k.W-k.w q)*(H/q*(1/gram S)) ≤ H/ell*s.height/q
  have dh : (r.delta:ℝ) ≤ 1/2 := hδ.2
  have np : 0 ≤ H := mul_nonneg (by linarith) (by positivity)
  have fee := amplitude_le r n q s (valid n hn hc) prime.pos left hl
  have hfee : (oddAmplitude r s.lo:ℝ) ≤ (s.height:ℝ)*((f.radius:ℝ)+f.gain) := by exact_mod_cast cap
  have charge : (k.W-k.w q)*ell ≤ (s.height:ℝ)*gram S := by
    have p := mul_le_mul_of_nonneg_right (fee.trans hfee) ep.le
    exact p.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left gr (show (0:ℝ) ≤ s.height by exact_mod_cast hh))
  have G := (mul_pos spos ep).trans_le gr
  have feeRatio : (k.W-k.w q)/gram S ≤ (s.height:ℝ)/ell := (div_le_div_iff₀ G ep).mpr charge
  have wide := mul_le_mul_of_nonneg_left feeRatio (div_nonneg np qp.le)
  convert wide using 1 <;> ring

#print axioms fullFee_sound
end
end ClosedCusp.SmoothFee
