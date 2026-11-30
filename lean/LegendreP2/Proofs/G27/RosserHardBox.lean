import LegendreP2.Proofs.G27.RosserHardAxis

/-! S7 FOURIER_PROOF §§1,4. B4b and B5 for an actual rectangle of odd
tree denominators and prime marks, with the original common shift -1/2. -/

noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

/-- Lower and upper phase endpoints allow one bound for every intervening
phase as required by B5, for signed and absolute coefficients alike. -/
def oddBoxPrice (U V a b η L Ylo Yhi : ℝ) : ℝ :=
  let P := 4 + 3/Real.pi * Real.log (2 + 12*Yhi/(U^2*V))
  Real.sqrt (a*η*b)*U*Real.sqrt V +
    b*Real.sqrt (a*P)*Real.sqrt U*V +
    Real.sqrt (a*b*L/(2*Real.pi))*(U*V)^(3/2 : ℝ)/Real.sqrt Ylo +
    4*(2/Real.pi)^(1/4 : ℝ)*Real.sqrt a*b*U^(1/4 : ℝ)*V^(3/4 : ℝ)*Yhi^(1/4 : ℝ)

theorem oddBox_frequency (f : FourierAPI) (U V X H a b η L : ℝ) (I J : Finset ℕ)
    (w : ℕ → ℝ) (hu : 2 ≤ U) (hv : 2 ≤ V) (hx : 0 < X)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 ≤ η)
    (hi : I ⊆ oddAxis U) (hj : J ⊆ oddAxis V) (hI : (I.card:ℝ) ≤ a*U)
    (hJ : (J.card:ℝ) ≤ b*V) (hηU : ((oddAxis U).card:ℝ) ≤ η*U)
    (hL : 1+Real.log V ≤ L) (hw : ∀ d ∈ I, |w d| ≤ 1) :
    FrequencyMajorant I J (fun d => ‖(w d : ℂ)‖) (fun _ => ‖(1 : ℂ)‖) X H
      (fun k => oddBoxPrice U V a b η L (k*X) (k*(X+H))) := by
  intro k hk y hy A B hA hB
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlo := mul_le_mul_of_nonneg_left hy.1 hk'.le
  have hhi := mul_le_mul_of_nonneg_left hy.2 hk'.le
  have hpos := mul_pos hk' (hx.trans_le hy.1)
  have hU : 0 < U := by linarith
  have hV : 0 < V := by linarith
  have hI' d hd : ‖A d‖ ≤ 1 :=
    (hA d hd).trans (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hw d hd)
  have hJ' (p : ℕ) (hp : p ∈ J) : ‖B p‖ ≤ 1 := by simpa using hB p hp
  apply (f.odd U V ((k:ℝ)*y) a b η L I J A B hu hv hpos ha hb hη hi hj hI hJ hηU hL
    hI' hJ').trans
  unfold oddBoxPrice
  have hlog : Real.log (2+12*((k:ℝ)*y)/(U^2*V)) ≤
      Real.log (2+12*((k:ℝ)*(X+H))/(U^2*V)) := by
    apply Real.log_le_log (by positivity)
    gcongr
  have hP : Real.sqrt (a*(4+3/Real.pi*Real.log (2+12*((k:ℝ)*y)/(U^2*V)))) ≤
      Real.sqrt (a*(4+3/Real.pi*Real.log (2+12*((k:ℝ)*(X+H))/(U^2*V)))) := by
    gcongr
  have hpow : ((k:ℝ)*y)^(1/4:ℝ) ≤ ((k:ℝ)*(X+H))^(1/4:ℝ) :=
    Real.rpow_le_rpow hpos.le hhi (by norm_num)
  dsimp only
  gcongr
  all_goals first | assumption | positivity | exact Real.sqrt_le_sqrt hlo

private theorem axis_bounds {u : ℕ} {U : ℝ} (hu : u ∈ oddAxis U) :
    U/2 < (u:ℝ) ∧ (u:ℝ) ≤ U := by
  obtain ⟨h, _⟩ := mem_filter.mp hu
  obtain ⟨hl, hr⟩ := mem_Ioc.mp h
  exact ⟨(Nat.floor_lt' (by omega : u ≠ 0)).mp hl,
    (Nat.le_floor_iff' (by omega : u ≠ 0)).mp hr⟩

/-- One dyadic box. The DC fee is paid on the actual weights. The B4b
majorant is uniform under every reweighting permitted by B5. -/
theorem hardTreeBox_bound (f : FourierAPI) (U V a b η L : ℝ) (I J : Finset ℕ)
    (n K : ℕ) (w : ℕ → ℝ) (hu : 2 ≤ U) (hv : 2 ≤ V) (hn : 0 < n) (hK : 1 ≤ K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 ≤ η)
    (hi : I ⊆ oddAxis U) (hj : J ⊆ oddAxis V) (hI : (I.card:ℝ) ≤ a*U)
    (hJ : (J.card:ℝ) ≤ b*V) (hηU : ((oddAxis U).card:ℝ) ≤ η*U)
    (hL : 1+Real.log V ≤ L) (hw : ∀ d ∈ I, |w d| ≤ 1) :
    |hardTreeSum I J w n| ≤
      (∑ d ∈ I, |w d|)*(J.card:ℝ)/(K+1:ℝ) +
      2*∑ k ∈ Icc 1 K, oddBoxPrice U V a b η L (k*((n:ℝ)^2/2))
        (k*((n:ℝ)^2/2+n)) * hardPrice K k n ((U/2)*(V/2)) := by
  let r : FourierBox := ⟨I,J,U/2,U,V/2,V,by linarith,by linarith,by linarith,
    by linarith, fun _ hd => ⟨(axis_bounds (hi hd)).1.le,(axis_bounds (hi hd)).2⟩,
    fun _ hp => ⟨(axis_bounds (hj hp)).1.le,(axis_bounds (hj hp)).2⟩⟩
  have hfreq := oddBox_frequency f U V ((n:ℝ)^2/2) n a b η L I J w hu hv (by positivity)
    ha hb hη hi hj hI hJ hηU hL hw
  have h := f.hard r (fun d => (w d : ℂ)) (fun _ => 1) ((n:ℝ)^2/2) n (-(1/2)) K _
    (by positivity) hK hfreq
  dsimp only [r] at h
  rw [← hardTreeSum_cast, Complex.norm_real, Real.norm_eq_abs] at h
  simpa only [Complex.norm_real, Real.norm_eq_abs, norm_one, sum_const, nsmul_eq_mul, mul_one]
    using h

end LegendreP2.Proofs.G27
