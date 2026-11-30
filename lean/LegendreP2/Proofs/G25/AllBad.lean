import LegendreP2.Proofs.G25.BadBudget
import LegendreP2.Proofs.G25.PositiveDomain

/-! S9 §§5–6. Pay the seven frozen hybrid bad-square columns by the
30-wheel split applied to each actual window, with T = floor(n/10^8).
The two small-prime prices keep the V subtraction in the Greaves weight. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton LegendreP2.Interval
noncomputable section

private def logFloor : Fin 7 → ℚ := ![54,55,57,58,60,62,64]

private def price (i : Fin 7) (t : ℚ) := t/logFloor i - 19/1000

private def costPerN (i : Fin 7) : ℚ :=
  (8/30)*2*(price i 7*(133/100000) + price i 10/1998 + 1/39998) + 1/500000

private theorem badRowChecks : ∀ i : Fin 7,
    let r := (hybridRow i).band
    let hi := r.hi.getD 0
    r.hi = some hi ∧ 105 ≤ r.lo ∧ 0 < r.tau ∧ 0 ≤ r.a ∧
      4701/1000 ≤ r.tau*r.a*r.lo ∧ 0 < logFloor i ∧ logFloor i ≤ r.tau*r.lo ∧
      19/1000 ≤ r.V ∧ r.U-r.V ≤ 1 ∧ 0 ≤ price i 7 ∧ 0 ≤ price i 10 ∧
      0 ≤ costPerN i ∧ costPerN i*(r.tau*hi) ≤ 2*(1-r.delta)*(hybridPrices i).bad := by
  decide +kernel

private theorem anchors :
    (10^22:ℝ) ≤ Real.exp (105/2) ∧ (110:ℝ) < Real.exp (4701/1000) ∧
      (1000:ℝ) ≤ Real.exp 7 ∧ (20000:ℝ) ≤ Real.exp 10 := by
  have lower (a b : ℚ) (h : a ≤ (expPoint 16 b).lo) : (a:ℝ) ≤ Real.exp (b:ℝ) :=
    (Rat.cast_le.mpr h).trans (expPoint_sound 16 b).1
  have h₁ := lower (10^22) (105/2) (by decide +kernel)
  have h₂ := lower (11001/100) (4701/1000) (by decide +kernel)
  have h₃ := lower 1000 7 (by decide +kernel)
  have h₄ := lower 20000 10 (by decide +kernel)
  push_cast at h₁ h₂ h₃ h₄
  exact ⟨h₁,(by norm_num : (110:ℝ) < 11001/100).trans_le h₂,h₃,h₄⟩

private theorem cofactor_budget (n : ℕ) (hn : (10^22:ℝ) ≤ n) :
    let T := n / 100000000
    31*((T+1:ℕ):ℝ) + (((n^2+2*n)/(T+1)^2:ℕ):ℝ) ≤ (n:ℝ)/500000 := by
  let T := n / 100000000
  have h : n+1 ≤ 100000000*(T+1) := by dsimp [T]; omega
  have hj : (n^2+2*n)/(T+1)^2 ≤ 10^16 := by
    apply Nat.div_le_of_le_mul
    calc
      _ ≤ (n+1)^2 := by nlinarith
      _ ≤ (100000000*(T+1))^2 := Nat.pow_le_pow_left h 2
      _ = _ := by ring
  have ht : T * 100000000 ≤ n := Nat.div_mul_le_self .. 
  have hj' : (((n^2+2*n)/(T+1)^2:ℕ):ℝ) ≤ 10^16 := by exact_mod_cast hj
  have ht' : (T:ℝ)*100000000 ≤ n := by exact_mod_cast ht
  change 31*((T+1:ℕ):ℝ)+_ ≤ _
  push_cast
  linarith only [hj',ht',hn]

theorem hybridBad_all (table : type_of% lowTableChecks)
    (split : type_of% squareSplit_sound) (wheel : type_of% wheelCap_sound)
    (geom : type_of% band_geometry) (degree : type_of% degreeOK_of_test)
    (i : Fin 7) : HybridBadJob i := by
  intro n hn hc
  let r := (hybridRow i).band
  let k := r.kernel n
  let hi := r.hi.getD 0
  let T := n/100000000
  obtain ⟨hhi,hlo,ht,ha,hz,hd,hdlo,hv,hw,hx,hy,hcost,hbudget⟩ := badRowChecks i
  have hL := hc.1
  have hH := hc.2 hi (by exact hhi)
  have ht' : 0 < (r.tau:ℝ) := Rat.cast_pos.mpr ht
  have hl : (105:ℝ) ≤ logX n := (by exact_mod_cast hlo : (105:ℝ) ≤ r.lo).trans hL
  have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n from hn)
  have expn : Real.exp (logX n/2) = n := by
    rw [logX,Real.log_pow]; push_cast
    rw [show 2*Real.log n/2 = Real.log n by ring,Real.exp_log npos]
  obtain ⟨hlarge,h110,h1000,h20000⟩ := anchors
  have hn' : (10^22:ℝ) ≤ n :=
    hlarge.trans ((Real.exp_le_exp.mpr (by linarith only [hl])).trans_eq expn)
  have ell_eq : Real.log k.D = (r.tau:ℝ)*logX n := Real.log_exp _
  have hfloor : (logFloor i:ℝ) ≤ Real.log k.D := by
    rw [ell_eq]
    exact (by exact_mod_cast hdlo : (logFloor i:ℝ) ≤ (r.tau:ℝ)*r.lo).trans
      (mul_le_mul_of_nonneg_left hL ht'.le)
  have ellpos := (Rat.cast_pos.mpr hd).trans_le hfloor
  have hV : (19/1000:ℝ) ≤ k.V := by
    change (19/1000:ℝ) ≤ (r.V:ℝ)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hv
  have hW : k.W ≤ 1 := by change (r.U:ℝ)-r.V ≤ 1; exact_mod_cast hw
  have hz' : (110:ℝ) < k.z := by
    change 110 < Real.exp ((r.tau:ℝ)*logX n) ^ (r.a:ℝ)
    rw [← Real.exp_mul,mul_right_comm]
    apply h110.trans_le (Real.exp_le_exp.mpr ?_)
    exact (show (4701/1000:ℝ) ≤ (r.tau:ℝ)*r.a*r.lo by
      simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_mul] using
        (Rat.cast_le (K := ℝ)).mpr hz).trans
      (mul_le_mul_of_nonneg_left hL (mul_nonneg ht'.le (Rat.cast_nonneg.mpr ha)))
  have price_le (t : ℚ) (tn : 0 ≤ t) (tp : 0 ≤ price i t)
      (p : ℕ) (hp : (p:ℝ) ≤ Real.exp (t:ℝ)) : badPriceAt k p ≤ (price i t:ℝ) := by
    have hpLog : Real.log p ≤ (t:ℝ) := by
      by_cases h : p=0
      · simpa [h] using (Rat.cast_nonneg (K:=ℝ)).mpr tn
      · exact (Real.log_le_iff_le_exp (by positivity)).mpr hp
    refine max_le (Rat.cast_nonneg.mpr tp) ((min_le_right ..).trans ?_)
    change _ ≤ ((t / logFloor i - 19/1000 : ℚ):ℝ)
    push_cast
    apply sub_le_sub _ hV
    exact (div_le_div_of_nonneg_right hpLog ellpos.le).trans
      (div_le_div_of_nonneg_left (Rat.cast_nonneg.mpr tn) (Rat.cast_pos.mpr hd) hfloor)
  have h7 (p : ℕ) (h : p ≤ 1000) := price_le 7 (by decide) hx p
    ((by exact_mod_cast h : (p:ℝ) ≤ 1000).trans (by exact_mod_cast h1000))
  have h10 (p : ℕ) (h : p ≤ 20000) := price_le 10 (by decide) hy p
    ((by exact_mod_cast h : (p:ℝ) ≤ 20000).trans (by exact_mod_cast h20000))
  have hcap := squareSplit_thirty_prices n T k _ _ (Rat.cast_nonneg.mpr hx)
    (Rat.cast_nonneg.mpr hy) hz' h7 h10 (fun _ => max_le zero_le_one ((min_le_left ..).trans hW))
  have tab := table (hybridRow i) (List.getElem_mem ..)
  obtain ⟨hk,_,_⟩ := geom r n hn hc tab.1 (degree _ _ tab.2.1)
  have paid := split wheel n 30 T hn (by decide) k hk (by
    intro p hp
    have h := Nat.le_of_dvd (by decide : 0 < 30) (Nat.dvd_of_mem_primeFactors hp)
    exact (by exact_mod_cast h : (p:ℝ) ≤ 30).trans_lt ((by norm_num : (30:ℝ)<110).trans hz'))
    r.delta ⟨Rat.cast_nonneg.mpr tab.1.2.2.2.1,by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr tab.1.2.2.2.2.1⟩
  have frac : squareSplitCap n 30 T k ≤ (n:ℝ)*costPerN i := by
    have htail := cofactor_budget n hn'
    change 31*((T+1:ℕ):ℝ)+_ ≤ _ at htail
    unfold costPerN
    push_cast
    linarith only [hcap,htail]
  apply (paid.trans frac).trans
  have fell : 0 < (r.tau:ℝ)*logX n := ell_eq ▸ ellpos
  change _ ≤ ((1-(r.delta:ℝ))*(2*n)/((r.tau:ℝ)*logX n))*(hybridPrices i).bad
  rw [div_mul_eq_mul_div,le_div_iff₀ fell,mul_assoc]
  have hrow : (costPerN i:ℝ)*((r.tau:ℝ)*hi) ≤ 2*(1-(r.delta:ℝ))*(hybridPrices i).bad := by
    exact_mod_cast hbudget
  have bound := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH ht'.le)
    (Rat.cast_nonneg.mpr hcost)).trans hrow
  exact (mul_le_mul_of_nonneg_left bound npos.le).trans_eq (by ring)

end
end LegendreP2.Proofs.G25
