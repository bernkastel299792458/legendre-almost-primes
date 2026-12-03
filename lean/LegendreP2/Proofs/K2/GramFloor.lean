import LegendreP2.Proofs.G13.EulerGamma
import Mathlib.NumberTheory.Harmonic.Bounds
import LegendreP2.Proofs.K2.Tariff

/-! S1 SINGLETON (1). Quantitative Gram lower bounds log R + c for R ≥ 5000 … 100000.
Ported verbatim (namespace renamed) from the H25A task by work/port.py. -/

-- ==== from H25A FutureSquare34Part01.lean lines 113-461 ====

/-! S9 finite-radius Selberg charges. The initial five-prime cutoff uses the
reciprocal error estimate of G13.ShortPrefix. Subsequent prime insertions
use a lower estimate at R/p and an independently bounded upper at R/p². -/
noncomputable section
open Finset Real LegendreP2.Skeleton LegendreP2.Proofs.G13 LegendreP2.Interval
namespace LegendreP2.Proofs.K2.GramFloorA
open LegendreP2.Proofs.H25

set_option Elab.async false
set_option maxHeartbeats 2000000

private theorem mass_mono_radius (n : ℕ) : Monotone (mass (Nat.primesLE n)) := by
  intro x y hxy
  apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.ceil_mono hxy))
  intro i _ _
  apply mul_nonneg (by positivity) (prod_nonneg ?_)
  intro p hp
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
  have hi : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1.le
  unfold primeWeight
  split_ifs <;> positivity

private theorem mass_mono_primes (x : ℝ) (hx : 0 < x) :
    Monotone (fun n => mass (Nat.primesLE n) x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Nat.primesLE_succ]
  split_ifs with hp
  · rw [mass_insert (fun _ => Nat.prime_of_mem_primesLE) hp (Nat.notMem_primesLE _)]
    have hp1 : (1 : ℝ) < (n+1 : ℕ) := by exact_mod_cast hp.one_lt
    have hden : (↑(n+1 : ℕ) : ℝ) ≤ (↑(n+1 : ℕ) : ℝ)^2 := by
      nlinarith only [hp1, sq_nonneg ((↑(n+1 : ℕ) : ℝ)-1)]
    have hrad := mass_mono_radius n (div_le_div_of_nonneg_left hx.le (by positivity) hden)
    exact le_add_of_nonneg_right (mul_nonneg (by unfold kernel; positivity) (sub_nonneg.mpr hrad))
  · rfl

private theorem empty_index (x : ℝ) (hx : 0 < x) :
    ∃ m : ℕ, ⌈x⌉₊ = m+1 ∧ (m : ℝ) < x ∧ x ≤ (m : ℝ) + 1 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hx).ne'
  exact ⟨m, hm, Nat.lt_ceil.mp (by omega), by simpa [hm] using Nat.le_ceil x⟩

private theorem empty_recip_error (x : ℝ) (hx : 0 < x) :
    |mass ∅ x - log x - eulerMascheroniConstant| ≤ 2 / x := by
  obtain ⟨m, hm, hmx, hxm⟩ := empty_index x hx
  rw [empty_mass m x hm]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp at hxm ⊢
    have hlog := log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [log_inv] at hlog
    have hx1 := (one_le_inv₀ hx).2 hxm
    rw [div_eq_mul_inv]
    exact abs_le.mpr ⟨by linarith [log_nonpos hx.le hxm, eulerMascheroniConstant_lt_two_thirds],
      by linarith [one_half_lt_eulerMascheroniConstant]⟩
  · have hm' : 0 < (m : ℝ) := by exact_mod_cast hm0
    have hγl := eulerMascheroniSeq_lt_eulerMascheroniConstant m
    have hγu := eulerMascheroniConstant_lt_eulerMascheroniSeq' m
    simp only [eulerMascheroniSeq, eulerMascheroniSeq', if_neg hm0.ne'] at hγl hγu
    have hl := log_le_sub_one_of_pos (div_pos (show 0 < (m : ℝ)+1 by positivity) hm')
    rw [log_div (by positivity) hm'.ne'] at hl
    have hr : ((m : ℝ)+1)/m - 1 = 1/m := by field_simp; ring
    rw [hr] at hl
    have h1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm0
    have h2 : (1 : ℝ)/m ≤ 2/x := (div_le_div_iff₀ hm' hx).2 (by linarith)
    exact abs_le.mpr ⟨by linarith [log_le_log hx hxm], by linarith [log_le_log hm' hmx.le]⟩

private def recipMoment (s : Finset ℕ) : ℝ :=
  2 * ∏ p ∈ s, (1 + kernel p * ((p : ℝ)+(p : ℝ)^2))

private theorem mass_recip_error (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (x : ℝ) (hx : 0 < x) :
    |mass s x - log x - center s| ≤ recipMoment s / x := by
  induction s using Finset.induction_on generalizing x with
  | empty => simpa [center, recipMoment] using empty_recip_error x hx
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self p s)
    have hs' := fun q hq => hs q (mem_insert_of_mem hq)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hk : 0 ≤ kernel p := by unfold kernel; positivity
    let E (u : ℝ) := mass s u - log u - center s
    have heq : mass (insert p s) x - log x - center (insert p s) =
        E x + kernel p * (E (x/p) - E (x/((p:ℝ)^2))) := by
      rw [mass_insert hs' hp hps, show center (insert p s) = center s + kernel p * log p by
        simp [center, sum_insert, hps, add_left_comm, add_comm]]
      simp only [E, log_div hx.ne' hp0.ne', log_div hx.ne' (pow_pos hp0 2).ne', log_pow]
      push_cast
      ring
    rw [heq]
    calc
      _ ≤ |E x| + kernel p * (|E (x/p)| + |E (x/((p:ℝ)^2))|) := by
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_of_nonneg hk]
        gcongr
        exact abs_sub _ _
      _ ≤ recipMoment s / x + kernel p * (recipMoment s / (x/p) +
            recipMoment s / (x/((p:ℝ)^2))) :=
        add_le_add (ih hs' x hx) (mul_le_mul_of_nonneg_left
          (add_le_add (ih hs' _ (div_pos hx hp0)) (ih hs' _ (div_pos hx (pow_pos hp0 2)))) hk)
      _ = _ := by
        simp only [recipMoment, prod_insert hps]
        field_simp
        <;> ring

private theorem small_prime_moment : recipMoment (Nat.primesLE 5) ≤ 60 := by
  have h : Nat.primesLE 5 = {2,3,5} := by decide
  rw [h]
  norm_num [recipMoment, kernel]


private def logFloor : ℕ → ℚ
  | 2 => 69314/100000
  | 3 => 109861/100000
  | 5 => 160943/100000
  | 7 => 194591/100000
  | 11 => 239789/100000
  | 13 => 256494/100000
  | 17 => 283321/100000
  | 19 => 294443/100000
  | 23 => 313549/100000
  | 29 => 336729/100000
  | 31 => 343398/100000
  | 37 => 361091/100000
  | 41 => 371357/100000
  | 43 => 376120/100000
  | 47 => 385014/100000
  | 53 => 397029/100000
  | 59 => 407753/100000
  | 61 => 411087/100000
  | 67 => 420469/100000
  | 71 => 426267/100000
  | 73 => 429045/100000
  | 79 => 436944/100000
  | 83 => 441884/100000
  | 89 => 448863/100000
  | 97 => 457471/100000
  | 101 => 461512/100000
  | 103 => 463472/100000
  | 107 => 467282/100000
  | 109 => 469134/100000
  | 113 => 472738/100000
  | 127 => 484418/100000
  | 131 => 487519/100000
  | 137 => 491998/100000
  | 139 => 493447/100000
  | 149 => 500394/100000
  | 151 => 501727/100000
  | 157 => 505624/100000
  | 163 => 509375/100000
  | 167 => 511799/100000
  | 173 => 515329/100000
  | 179 => 518738/100000
  | 181 => 519849/100000
  | 191 => 525227/100000
  | 193 => 526269/100000
  | 197 => 528320/100000
  | 199 => 529330/100000
  | 211 => 535185/100000
  | 223 => 540717/100000
  | 227 => 542495/100000
  | 229 => 543372/100000
  | 233 => 545103/100000
  | 239 => 547646/100000
  | 241 => 548479/100000
  | 251 => 552545/100000
  | _ => 0

private def logCheck (n : ℕ) : Bool :=
  if n.Prime then decide ((expPoint 16 (logFloor n)).hi ≤ (n:ℚ)) else true

private theorem logs0 : ∀ k : Fin 20, logCheck (0+k.val) = true := by decide +kernel
private theorem logs20 : ∀ k : Fin 20, logCheck (20+k.val) = true := by decide +kernel
private theorem logs40 : ∀ k : Fin 20, logCheck (40+k.val) = true := by decide +kernel
private theorem logs60 : ∀ k : Fin 20, logCheck (60+k.val) = true := by decide +kernel
private theorem logs80 : ∀ k : Fin 20, logCheck (80+k.val) = true := by decide +kernel
private theorem logs100 : ∀ k : Fin 20, logCheck (100+k.val) = true := by decide +kernel
private theorem logs120 : ∀ k : Fin 20, logCheck (120+k.val) = true := by decide +kernel
private theorem logs140 : ∀ k : Fin 20, logCheck (140+k.val) = true := by decide +kernel
private theorem logs160 : ∀ k : Fin 20, logCheck (160+k.val) = true := by decide +kernel
private theorem logs180 : ∀ k : Fin 20, logCheck (180+k.val) = true := by decide +kernel
private theorem logs200 : ∀ k : Fin 20, logCheck (200+k.val) = true := by decide +kernel
private theorem logs220 : ∀ k : Fin 20, logCheck (220+k.val) = true := by decide +kernel
private theorem logs240 : ∀ k : Fin 12, logCheck (240+k.val) = true := by decide +kernel

private theorem logs_ok (p : ℕ) (h : p ≤ 251) : logCheck p = true := by
  by_cases h0 : p < 20
  · have ha : 0 + (p - 0) = p := by omega
    exact ha ▸ (logs0 ⟨p-0,by omega⟩)
  by_cases h20 : p < 40
  · have ha : 20 + (p - 20) = p := by omega
    exact ha ▸ (logs20 ⟨p-20,by omega⟩)
  by_cases h40 : p < 60
  · have ha : 40 + (p - 40) = p := by omega
    exact ha ▸ (logs40 ⟨p-40,by omega⟩)
  by_cases h60 : p < 80
  · have ha : 60 + (p - 60) = p := by omega
    exact ha ▸ (logs60 ⟨p-60,by omega⟩)
  by_cases h80 : p < 100
  · have ha : 80 + (p - 80) = p := by omega
    exact ha ▸ (logs80 ⟨p-80,by omega⟩)
  by_cases h100 : p < 120
  · have ha : 100 + (p - 100) = p := by omega
    exact ha ▸ (logs100 ⟨p-100,by omega⟩)
  by_cases h120 : p < 140
  · have ha : 120 + (p - 120) = p := by omega
    exact ha ▸ (logs120 ⟨p-120,by omega⟩)
  by_cases h140 : p < 160
  · have ha : 140 + (p - 140) = p := by omega
    exact ha ▸ (logs140 ⟨p-140,by omega⟩)
  by_cases h160 : p < 180
  · have ha : 160 + (p - 160) = p := by omega
    exact ha ▸ (logs160 ⟨p-160,by omega⟩)
  by_cases h180 : p < 200
  · have ha : 180 + (p - 180) = p := by omega
    exact ha ▸ (logs180 ⟨p-180,by omega⟩)
  by_cases h200 : p < 220
  · have ha : 200 + (p - 200) = p := by omega
    exact ha ▸ (logs200 ⟨p-200,by omega⟩)
  by_cases h220 : p < 240
  · have ha : 220 + (p - 220) = p := by omega
    exact ha ▸ (logs220 ⟨p-220,by omega⟩)
  have ha : 240 + (p - 240) = p := by omega
  exact ha ▸ (logs240 ⟨p-240,by omega⟩)

private theorem logFloor_le (p : ℕ) (hp : p.Prime) (hs : p ≤ 251) :
    (logFloor p : ℝ) ≤ log (p:ℝ) := by
  have hh := logs_ok p hs
  simp only [logCheck, if_pos hp, decide_eq_true_eq] at hh
  have he := (expPoint_sound 16 (logFloor p)).2.trans ((Rat.cast_le (K := ℝ)).mpr hh)
  have hz : exp (logFloor p : ℝ) ≤ (p:ℝ) := by simpa using he
  exact (le_log_iff_exp_le (Nat.cast_pos.mpr hp.pos)).mpr hz

private theorem baseCenter : (1.1872:ℝ) ≤ center (Nat.primesLE 5) := by
  have h2 := logFloor_le 2 (by decide) (by decide)
  have h3 := logFloor_le 3 (by decide) (by decide)
  have h5 := logFloor_le 5 (by decide) (by decide)
  have en : Nat.primesLE 5 = {2,3,5} := by decide
  rw [en]
  norm_num [center,kernel,logFloor] at h2 h3 h5 ⊢
  linarith only [h2,h3,h5,euler_gamma_bounds.1]

private theorem lowerBase {x : ℝ} (hx : 0 < x) :
    log x+1.1872-60/x ≤ mass (Nat.primesLE 5) x := by
  have b := (abs_le.mp (mass_recip_error (Nat.primesLE 5)
    (fun _ => Nat.prime_of_mem_primesLE) x hx)).1
  have c := div_le_div_of_nonneg_right small_prime_moment hx.le
  linarith only [b,c,baseCenter]

private theorem sieved_le_gram (n : ℕ) {x : ℝ} (hx : 0 < x) :
    mass (Nat.primesLE n) x ≤ gram (gramSupport x x) := by
  let m := max n ⌈x⌉₊
  have hin : x ≤ (m:ℝ) :=
    (Nat.le_ceil x).trans (by exact_mod_cast (le_max_right n ⌈x⌉₊))
  rw [← mass_full x m hin]
  exact mass_mono_primes x hx (le_max_left ..)

private def term (B p : ℕ) : ℚ :=
  (logFloor p+1.1872-1.48-60*(p:ℚ)/B)/((p:ℚ)*(p-1:ℚ))

private def floorAt (B : ℕ) : ℕ → ℚ
  | 0 => 1.1872-60/(B:ℚ)
  | n+1 => floorAt B n + (if 5 < n+1 ∧ (n+1).Prime then term B (n+1) else 0)

private theorem addPrime (R : ℝ) (B n : ℕ) (hB : 0 < B) (hBR : (B:ℝ) ≤ R)
    (h5 : 5 ≤ n) (hp : (n+1).Prime) (hP : n+1 ≤ 251) (hsq : (n+1)^2 ≤ B) :
    mass (Nat.primesLE n) R + (term B (n+1):ℝ) ≤ mass (Nat.primesLE (n+1)) R := by
  let p := n+1
  have pb : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have p2 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have bp : 0 < (B:ℝ) := Nat.cast_pos.mpr hB
  have rp : 0 < R := bp.trans_le hBR
  have hsq' : (p:ℝ)^2 ≤ B := by exact_mod_cast hsq
  have x1 : 1 ≤ R/(p:ℝ)^2 := (one_le_div (sq_pos_of_pos pb)).mpr (hsq'.trans hBR)
  have low := (lowerBase (div_pos rp pb)).trans (mass_mono_primes (R/p) (div_pos rp pb) h5)
  have up := (sieved_le_gram n (zero_lt_one.trans_le x1)).trans ((LegendreP2.Proofs.G13.full_gram _ x1).2.1)
  rw [log_div rp.ne' pb.ne'] at low
  rw [log_div rp.ne' (pow_pos pb 2).ne',log_pow] at up
  have inv : 60/(R/(p:ℝ)) ≤ 60*(p:ℝ)/B := by
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) bp hBR
  have ker : 0 ≤ kernel p := by unfold kernel; positivity
  have logb := logFloor_le p hp hP
  have delta : (logFloor p : ℝ)+1.1872-1.48-60*(p:ℝ)/B ≤
      mass (Nat.primesLE n) (R/p)-mass (Nat.primesLE n) (R/(p:ℝ)^2) := by
    linarith only [low,up,inv,logb]
  have d := mul_le_mul_of_nonneg_left delta ker
  rw [Nat.primesLE_succ,if_pos hp,mass_insert (fun _ => Nat.prime_of_mem_primesLE) hp (Nat.notMem_primesLE _)]
  apply add_le_add le_rfl
  convert d using 1 <;> dsimp only [p,term,kernel] <;> push_cast <;> ring

private theorem lowerStages (R : ℝ) (B T : ℕ) (hB : 0 < B) (hBR : (B:ℝ) ≤ R)
    (ht : T ≤ 251) (hsq : T^2 ≤ B) (h5 : 5 ≤ T) :
    log R + (floorAt B T : ℝ) ≤ mass (Nat.primesLE T) R := by
  have b : 0 < (B:ℝ) := Nat.cast_pos.mpr hB
  have rpos : 0 < R := b.trans_le hBR
  induction T, h5 using Nat.le_induction with
  | base =>
    have h0 : floorAt B 5 = 1.1872-60/(B:ℚ) := by simp [floorAt]
    rw [h0]
    push_cast
    have div := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 60) b hBR
    linarith only [div,lowerBase rpos]
  | succ n hn ih =>
    have hp0 : 5 < n+1 := by omega
    have old := ih (by omega) (le_trans (Nat.pow_le_pow_left (Nat.le_succ n) 2) hsq)
    rw [floorAt]
    by_cases hp : (n+1).Prime
    · have yes : 5 < n+1 ∧ (n+1).Prime := ⟨hp0,hp⟩
      simp only [if_pos yes,Rat.cast_add]
      linarith only [old,addPrime R B n hB hBR hn hp ht hsq]
    · simpa only [hp,and_false,if_false,add_zero,Nat.primesLE_succ] using old

private theorem gram_floor (R : ℝ) (B T : ℕ) (gain : ℚ) (hB : 0 < B) (hBR : (B:ℝ) ≤ R)
    (ht : T ≤ 251) (hsq : T^2 ≤ B) (h5 : 5 ≤ T) (fee : gain ≤ floorAt B T) :
    log R + (gain:ℝ) ≤ gram (gramSupport R R) :=
  (add_le_add (le_refl (log R)) ((Rat.cast_le (K := ℝ)).mpr fee)).trans
    ((lowerStages R B T hB hBR ht hsq h5).trans
      (sieved_le_gram T ((Nat.cast_pos.mpr hB).trans_le hBR)))

theorem strong (R : ℝ) (hR : 100000 ≤ R) :
    log R + 1.31 ≤ gram (gramSupport R R) := by
  have e := gram_floor R 100000 251 (131/100) (by decide) (by exact_mod_cast hR)
    (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at e ⊢
  exact e

theorem twenty (R : ℝ) (hR : 20000 ≤ R) :
    log R + 1.30 ≤ gram (gramSupport R R) := by
  have e := gram_floor R 20000 139 (13/10) (by decide) (by exact_mod_cast hR)
    (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at e ⊢
  exact e

theorem ten (R : ℝ) (hR : 10000 ≤ R) :
    log R + 1.29 ≤ gram (gramSupport R R) := by
  have e := gram_floor R 10000 97 (129/100) (by decide) (by exact_mod_cast hR)
    (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at e ⊢
  exact e

theorem five (R : ℝ) (hR : 5000 ≤ R) :
    log R + 1.275 ≤ gram (gramSupport R R) := by
  have e := gram_floor R 5000 67 (51/40) (by decide) (by exact_mod_cast hR)
    (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at e ⊢
  exact e

#print axioms strong
end LegendreP2.Proofs.K2.GramFloorA
end
