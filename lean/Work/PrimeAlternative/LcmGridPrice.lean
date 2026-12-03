import PrimeAlternative.LcmAxis
import PrimeAlternative.LcmMoments
import PrimeAlternative.LcmSource.LcmRate

namespace PrimeAlternative.MovingLcm
open Finset Real LegendreP2.Skeleton LegendreP2.Proofs H28 G28
noncomputable section

private def coefs (L : ℝ) : Fin 4 → ℝ := ![1,sqrt (5/2),sqrt (2*L/π),sqrt (20/sqrt 2)]

private theorem four (F : ℝ → ℝ → ℝ) (Y L A ρ : ℝ) (yp : 0 < Y) :
    geFourTerms F Y L A (sqrt ρ) ρ 1 =
    ∑ i : Fin 4,(A*(coefs L i*sparse ρ (sqrt ρ) i*F ((geP4 i:ℝ)/4) ((geQ4 i:ℝ)/4)))*Y^(lcmPhi4 i:ℝ) := by
  have inv : Y^(-(1/2):ℝ)=(sqrt Y)⁻¹ := by rw [Real.rpow_neg yp.le,Real.sqrt_eq_rpow]
  norm_num [geFourTerms,coefs,sparse,geP4,geQ4,lcmPhi4,Fin.sum_univ_succ,inv,div_eq_mul_inv]
  ring

private theorem coef_bound (L : ℝ) (lh : 1 ≤ L) (i : Fin 4) :
    0 ≤ coefs L i ∧ coefs L i ≤ scales i*(if i=2 then L else 1) := by
  have sqr : sqrt (2*L/π) ≤ L := (Real.sqrt_le_iff).mpr ⟨by linarith,by
    rw [div_le_iff₀ pi_pos]
    nlinarith only [mul_le_mul_of_nonneg_left pi_gt_three.le (sq_nonneg L),sq_nonneg (L-1),lh]⟩
  have c1 : sqrt (5/2:ℝ) ≤ 8/5 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have c3 : sqrt (20/sqrt 2:ℝ) ≤ 19/5 := (show sqrt (20/sqrt 2:ℝ)<19/5 by interval_cert 20 14).le
  fin_cases i <;> dsimp [coefs,scales] <;> constructor <;>
    first | positivity | simpa using c1 | simpa using sqr | simpa using c3 | norm_num

private theorem sparse_bound {ρ u : ℝ} (rp : 0 ≤ ρ) (up : sqrt ρ ≤ u) (i : Fin 4) :
    0 ≤ sparse ρ (sqrt ρ) i ∧ sparse ρ (sqrt ρ) i ≤ sparse ρ u i := by
  fin_cases i <;> norm_num [sparse,rp,up]

theorem factor_pos (h : Profile) (hh : ∀j,0≤(h.bin j).2) (th : 0 ≤ h.tail) (i : Fin 4) : (0:ℝ) ≤ factor h i := by
  have pc := (quarter i).1
  have qc := (quarter i).2
  have dr : 0 ≤ dyadicRatio ((geP4 i:ℝ)/4) := Real.rpow_nonneg (by norm_num) _
  have rp := (Rat.cast_nonneg (K:=ℝ)).mp (dr.trans pc.2.1)
  apply Rat.cast_nonneg.mpr
  unfold factor Profile.fee
  exact div_nonneg (add_nonneg (sum_nonneg fun j _=>mul_nonneg (hh j) (pow_nonneg rp j))
    (div_nonneg (mul_nonneg th (pow_nonneg rp _)) (sub_nonneg.mpr pc.2.2.le))) (sub_nonneg.mpr qc.2.2.le)

theorem rate (data : Profile) {L t b rad ρ u A z Y : ℝ} (lh : 1 ≤ L) (rp : 0 ≤ ρ) (up : sqrt ρ ≤ u)
    (ap : 0 ≤ A) (zp : 0 ≤ z) (yp : 0 < Y) (hh : ∀j,0≤(data.bin j).2) (th : 0 ≤ data.tail)
    (P J : Finset ℕ) :
    let T:=exp ((t*b)*L)
    let R:=exp ((2*t*rad)*L)
    let D:=fun i=>z^4*spatial data A ρ u i
    let B:=fun i=>D i*exp (slope t b rad i*L)*(if i=2 then L else 1)
    lcmGridBill true T R Y L A ρ (fun j=>z^4*((data.bin j).2:ℝ)) P J ≤ ∑ i : Fin 4,B i*Y^(lcmPhi4 i:ℝ) := by
  intro T R D B
  let F := lcmGridMonomial true T R (fun j=>z^4*((data.bin j).2:ℝ)) P J
  rw [lcmGridTerms true T R Y L A ρ _ P J (exp_pos _) (exp_pos _) yp (by linarith) ap rp
    (fun j _=>mul_nonneg (pow_nonneg zp 4) (Rat.cast_nonneg.mpr (hh j)))]
  simp only [ite_true,reduceCtorEq]
  rw [four _ _ _ _ _ yp]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg yp.le _)
  have c := coef_bound L lh i
  have s := sparse_bound rp up i
  have m := monomial data P J T R z (exp_pos _).le (exp_pos _).le zp hh th i
  have geo : T^((geQ4 i:ℝ)/4)*R^((geP4 i:ℝ)/4)=exp (slope t b rad i*L) := by
    dsimp only [T,R,slope];rw [←Real.exp_mul,←Real.exp_mul,←exp_add];congr 1;ring
  rw [geo] at m
  have raw_non : 0 ≤ F ((geP4 i:ℝ)/4) ((geQ4 i:ℝ)/4) := by
    unfold F lcmGridMonomial
    apply sum_nonneg;intro x _;apply sum_nonneg;intro y _
    unfold lcmMonomial
    simp only [ite_true,reduceCtorEq]
    have g0 := (Rat.cast_nonneg (K:=ℝ)).mpr (hh y)
    have ay : (0:ℝ) ≤ oddBoxTop R y := by dsimp [oddBoxTop,R];positivity
    have ax : (0:ℝ) ≤ oddBoxTop T x := by dsimp [oddBoxTop,T];positivity
    positivity
  have cs := mul_le_mul c.2 s.2 s.1 (c.1.trans c.2)
  have cost := mul_le_mul cs m raw_non (mul_nonneg (c.1.trans c.2) (s.1.trans s.2))
  dsimp only [D,B,spatial]
  convert mul_le_mul_of_nonneg_left cost ap using 1 <;> ring

theorem grid (data : Profile) {L base t b rad ρ u A z κ H : ℝ} (lh : 1 ≤ L) (bp : 0 < base)
    (bl : base ≤ L) (kp : 0 ≤ κ) (five : 5 ≤ κ*L) (rp : 0 ≤ ρ) (up : sqrt ρ ≤ u)
    (ap : 0 ≤ A) (zp : 0 ≤ z) (hh : ∀j,0≤(data.bin j).2) (th : 0 ≤ data.tail)
    (h0 : 0 ≤ H) (hmax : H ≤ exp L/100)
    (Q S : Finset ℕ) (a : ℕ → ℝ) (K : ℕ) (kEq : K=⌈exp (κ*L)⌉₊)
    (qa : ∀ q∈Q, 0 < q ∧ (q:ℝ) ≤ exp ((t*b)*L))
    (ma : ∀ m∈lcmSupport S, 0 < m ∧ (m:ℝ) ≤ exp ((2*t*rad)*L))
    (ql : 1+log (2*exp ((t*b)*L)+2) ≤ L) (ml : 1+log (2*exp ((2*t*rad)*L)+2) ≤ L)
    (qm : let T:=exp ((t*b)*L); ∀ i∈Q.image (oddBin T), ((boxFiber Q (oddBin T) i).card:ℝ) ≤ ρ*oddBoxTop T i)
    (am : ∀q∈Q,|a q| ≤ A)
    (energy : let R:=exp ((2*t*rad)*L); let M:=lcmSupport S; ∀j∈M.image (oddBin R),
        (∑ m∈boxFiber M (oddBin R) j,|lcmCoeff S (selbergCoeff S) m|^2) ≤
            (z^4*((data.bin j).2:ℝ))^2*oddBoxTop R j) :
    (lcmSignal Q S a).ac (exp L) H K ≤ 2*L*∑ i : Fin 4,
      z^4*spatial data A ρ u i*fee base κ i*exp ((slope t b rad i+MovingGE.shift κ i)*L) := by
  let T:=exp ((t*b)*L)
  let R:=exp ((2*t*rad)*L)
  let M':=lcmSupport S
  let D:=fun i=>z^4*spatial data A ρ u i
  let hs:=fun j=>z^4*((data.bin j).2:ℝ)
  let B:=fun i=>D i*exp (slope t b rad i*L)*(if i=2 then L else 1)
  let E:=Env D (slope t b rad) L
  have d0 (i : Fin 4) : 0 ≤ D i := by
    have sc : 0 ≤ scales i := by fin_cases i <;> norm_num [scales]
    have sp := sparse_bound rp up i
    exact mul_nonneg (pow_nonneg zp 4) (mul_nonneg (mul_nonneg (mul_nonneg ap sc) (sp.1.trans sp.2)) (factor_pos data hh th i))
  have lp : 0 < L := bp.trans_le bl
  have ep : 0 ≤ E.flat ∧ 0 ≤ E.inverse ∧ 0 ≤ E.fourth := by
    have x:=d0 0;have y:=d0 1;have z:=d0 2;have w:=d0 3
    dsimp [E,Env];constructor;positivity;constructor <;> positivity
  apply (lcmACGrid Q S a (exp L) H K (exp_pos _) h0 (oddBin T) (oddBin R)
    (fun i j=>lcmRectangle true (oddBoxTop T i) (oddBoxTop R j)) (lcmGridValid Q M' true T R qa ma)
    E (M base L κ) ep (moments bp bl kp five kEq) _).trans
  · exact normalized D (slope t b rad) bp bl d0
  · intro k hk y hy
    have ky : 0 < k := (mem_Icc.mp hk).1
    have yy : exp L ≤ y ∧ y ≤ exp L+H := by
      rcases mem_insert.mp hy with v|v
      · subst y;exact ⟨le_rfl,by linarith⟩
      · rw [mem_singleton.mp v];exact ⟨by linarith,le_rfl⟩
    have yp := mul_pos (Nat.cast_pos.mpr ky : (0:ℝ) < k) ((exp_pos _).trans_le yy.1)
    have recv := lcmGridSpacing Q M' a _ true T R _ L A ρ hs yp lp.le ap rp qa ma ql ml qm am
      (fun j hj=>⟨mul_nonneg (pow_nonneg zp 4) (Rat.cast_nonneg.mpr (hh j)),energy j hj⟩)
    have pay := rate data (t:=t) (b:=b) (rad:=rad) lh rp up ap zp yp hh th (Q.image (oddBin T)) (M'.image (oddBin R))
    have bb (i : Fin 4) : 0 ≤ B i := by
      have x:=d0 i;dsimp [B];split <;> positivity
    exact recv.trans (pay.trans ((lcmEndpointRate B (exp L) H y k ky (exp_pos _) yy.1 yy.2 bb).trans
      (endpoint B D (slope t b rad) L H h0 hmax d0 (fun _=>rfl) k)))

#print axioms grid
end
end PrimeAlternative.MovingLcm

