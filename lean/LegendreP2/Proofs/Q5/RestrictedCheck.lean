import LegendreP2.Proofs.Q5.RestrictedGram
import LegendreP2.Proofs.K3.GramK3
import LegendreP2.Interval.Exp

/-! Q5 (B), rational checkers for the restricted Gram sum `G(R,C) = gram (gramSupport R C)`.

All functions below are rational and decidable; the Python mirror `py/q5_gram.py` evaluates the
same formulas.  `E` is the Mertens tier (5, 2, 21/50 for `log C ≥ 7, 11, 23`).

1. **Slab form** (K1/S8 square models, `R = e^{rℓ}`, `C = e^{cℓ}`, all `ℓ ≥ lo`), mirror of the
   engine's `main_s5.gram(r,c,ell)`:
     `slabG·ℓ + slabD ≤ G(e^{rℓ}, e^{cℓ})`,
     `slabG = r - I·(rλ - (r-c) + (r-c)·ε)`, `slabD = X - I·1.48·(λ + ε)`, `ε = E/(c·lo)³`,
   with witnesses `λ ≥ log(r/c)` (checked by `expPoint lp`, `lp` Taylor terms), `I ≥ e^{c·lo}/(e^{c·lo}-1)` and a full-Gram floor `X`
   (G13 `1.332 - 12·e^{-r·lo/3}` or the K3 constants 1.3276/1.3272/1.3266/1.325).
2. **Integer radius** (S9 square leaves, `R ∈ ℕ`, any real `C ≥ eᵃ`):
     `natLower  = bl + bonus3 R - I·(bλ - (b-a) + (b-a)·E/a³ + 1.48·(λ + E/a³))  ≤ G(R,C)`,
     `natTwice  = bl + bonus3 R - I·(λ + E/a³) ≤ G(R,C)`   when `R ≤ 2eᵃ`,
   with `bl ≤ log R ≤ b`, `λ ≥ log b - log a`; `bonus3` is K3's full-Gram floor table.
3. **Upper bounds** (pair pricing `G(R/p, C)`), `C ≤ eᵃ`, `eᵇ ≤ R ≤ C²`:
     `G(R,C) ≤ bh + 1.48 - (bμ - (b-a) - (b-a)·E/a³)`,   `μ ≤ log b - log a`, `log R ≤ bh`,
   and for `R ≤ 2C`: `G(R,C) ≤ bh + 1.48 - (μ - E/a³)`. -/

noncomputable section
namespace LegendreP2.Proofs.Q5.RestrictedCheck
open LegendreP2.Skeleton LegendreP2.Interval LegendreP2.Proofs.Q5.RestrictedGram
open LegendreInputs (PrimeEstimates)

/-- Mertens tier as a rational check. -/
def TierQ (a E : ℚ) : Prop := (23 ≤ a ∧ E = 21/50) ∨ (11 ≤ a ∧ E = 2) ∨ (7 ≤ a ∧ E = 5)

instance (a E : ℚ) : Decidable (TierQ a E) := by unfold TierQ; infer_instance

theorem tier_of {a E : ℚ} (h : TierQ a E) {t : ℝ} (ht : (a:ℝ) ≤ t) : Tier t (E:ℝ) := by
  rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · left; exact ⟨(by exact_mod_cast h1 : (23:ℝ) ≤ a).trans ht, by norm_num⟩
  · right; left; exact ⟨(by exact_mod_cast h1 : (11:ℝ) ≤ a).trans ht, by norm_num⟩
  · right; right; exact ⟨(by exact_mod_cast h1 : (7:ℝ) ≤ a).trans ht, by norm_num⟩

theorem loss_nonneg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ b*(Real.log b - Real.log a) - (b-a) := by
  have hb : 0 < b := ha.trans_le hab
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne', inv_div] at h
  have : b*(1 - a/b) = b - a := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h hb.le]

theorem infl_le {a : ℝ} {y I : ℚ} (hy : 1 < y) (hya : (y:ℝ) ≤ Real.exp a)
    (hI : y ≤ I*(y-1)) : Real.exp a/(Real.exp a-1) ≤ I := by
  have hy' : (1:ℝ) < y := by exact_mod_cast hy
  have hI' : (y:ℝ) ≤ I*((y:ℝ)-1) := by exact_mod_cast hI
  have e1 : 1 < Real.exp a := hy'.trans_le hya
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem exp_lo (p : ℕ) (q : ℚ) : (((expPoint p q).lo : ℚ) : ℝ) ≤ Real.exp q :=
  (expPoint_sound p q).1

theorem exp_hi (p : ℕ) (q : ℚ) : Real.exp q ≤ (((expPoint p q).hi : ℚ) : ℝ) :=
  (expPoint_sound p q).2

/-! ### 1. Slab form -/

structure SlabWit where
  lp : ℕ
  lam : ℚ
  E : ℚ
  infl : ℚ
  X : ℚ
  eps : ℚ

/-- The five admissible full-Gram floors at radius `e^{r·lo}`. -/
def FloorOK (r lo X eps : ℚ) : Prop :=
  ((expPoint 18 (-(r*lo)/3)).hi ≤ eps ∧ X ≤ 1332/1000 - 12*eps) ∨
  (5000000 ≤ (expPoint 16 (r*lo)).lo ∧ X ≤ 3319/2500) ∨
  (2000000 ≤ (expPoint 16 (r*lo)).lo ∧ X ≤ 1659/1250) ∨
  (1000000 ≤ (expPoint 16 (r*lo)).lo ∧ X ≤ 6633/5000) ∨
  (500000 ≤ (expPoint 16 (r*lo)).lo ∧ X ≤ 53/40)

instance (r lo X eps : ℚ) : Decidable (FloorOK r lo X eps) := by unfold FloorOK; infer_instance

def SlabOK (r c lo : ℚ) (w : SlabWit) : Prop :=
  0 < c ∧ c ≤ r ∧ 0 < lo ∧ TierQ (c*lo) w.E ∧
  r ≤ c * (expPoint w.lp w.lam).lo ∧
  1 < (expPoint 16 (c*lo)).lo ∧ (expPoint 16 (c*lo)).lo ≤ w.infl * ((expPoint 16 (c*lo)).lo - 1) ∧
  FloorOK r lo w.X w.eps ∧ 0 ≤ r*w.lam - (r-c)

instance (r c lo : ℚ) (w : SlabWit) : Decidable (SlabOK r c lo w) := by
  unfold SlabOK; infer_instance

def slabG (r c lo : ℚ) (w : SlabWit) : ℚ :=
  r - w.infl*(r*w.lam - (r-c) + (r-c)*(w.E/(c*lo)^3))
def slabD (r c lo : ℚ) (w : SlabWit) : ℚ :=
  w.X - w.infl*(37/25)*(w.lam + w.E/(c*lo)^3)

theorem floor_sound {r lo X eps : ℚ} (h : FloorOK r lo X eps) (hr : 0 ≤ r) {ℓ : ℝ}
    (hlo : (0:ℝ) ≤ lo) (hl : (lo:ℝ) ≤ ℓ) :
    (r:ℝ)*ℓ + X ≤ gram (gramSupport (Real.exp (r*ℓ)) (Real.exp (r*ℓ))) := by
  have hr' : (0:ℝ) ≤ r := by exact_mod_cast hr
  have mono : Real.exp ((r:ℝ)*lo) ≤ Real.exp (r*ℓ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl hr')
  have big (B : ℚ) (hB : B ≤ (expPoint 16 (r*lo)).lo) : (B:ℝ) ≤ Real.exp (r*ℓ) := by
    have h1 := exp_lo 16 (r*lo)
    have h2 : (B:ℝ) ≤ ((expPoint 16 (r*lo)).lo : ℝ) := by exact_mod_cast hB
    push_cast at h1
    linarith
  have rl0 : (0:ℝ) ≤ r*ℓ := mul_nonneg hr' (hlo.trans hl)
  rcases h with ⟨he, hX⟩ | ⟨hB, hX⟩ | ⟨hB, hX⟩ | ⟨hB, hX⟩ | ⟨hB, hX⟩
  · obtain ⟨_, _, low⟩ := G13.full_gram (Real.exp (r*ℓ)) (Real.one_le_exp rl0)
    rw [Real.log_exp] at low
    have pw : Real.exp ((r:ℝ)*ℓ) ^ (-(1/3:ℝ)) ≤ eps := by
      rw [← Real.exp_mul]
      have e := exp_hi 18 (-(r*lo)/3)
      have e2 : ((expPoint 18 (-(r*lo)/3)).hi : ℝ) ≤ eps := by exact_mod_cast he
      push_cast at e
      refine (Real.exp_le_exp.mpr ?_).trans (e.trans e2)
      nlinarith [mul_le_mul_of_nonneg_left hl hr']
    have hX' := (Rat.cast_le (K := ℝ)).mpr hX
    push_cast at hX'
    linarith
  · have g := LegendreP2.Proofs.K3.GramFloor3.fivemil _ (big _ hB)
    rw [Real.log_exp] at g
    have : (X:ℝ) ≤ ((3319/2500:ℚ):ℝ) := by exact_mod_cast hX
    linarith
  · have g := LegendreP2.Proofs.K3.GramFloor3.twomil _ (big _ hB)
    rw [Real.log_exp] at g
    have : (X:ℝ) ≤ ((1659/1250:ℚ):ℝ) := by exact_mod_cast hX
    linarith
  · have g := LegendreP2.Proofs.K3.GramFloor3.mil _ (big _ hB)
    rw [Real.log_exp] at g
    have : (X:ℝ) ≤ ((6633/5000:ℚ):ℝ) := by exact_mod_cast hX
    linarith
  · have g := LegendreP2.Proofs.K3.GramFloor3.half _ (big _ hB)
    rw [Real.log_exp] at g
    have : (X:ℝ) ≤ ((53/40:ℚ):ℝ) := by exact_mod_cast hX
    linarith

/-- **Q5 (B1).** Restricted Gram lower bound on a slab, all `ℓ ≥ lo`. -/
theorem slab_lower (h : PrimeEstimates) (r c lo : ℚ) (w : SlabWit) (ok : SlabOK r c lo w)
    (ℓ : ℝ) (hl : (lo:ℝ) ≤ ℓ) :
    (slabG r c lo w : ℝ)*ℓ + slabD r c lo w ≤
      gram (gramSupport (Real.exp (r*ℓ)) (Real.exp (c*ℓ))) := by
  obtain ⟨hc, hcr, hlo, tier, hlam, hy1, hyI, floor, loss0⟩ := ok
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have hcr' : (c:ℝ) ≤ r := by exact_mod_cast hcr
  have hlo' : (0:ℝ) < lo := by exact_mod_cast hlo
  have hℓ : 0 < ℓ := hlo'.trans_le hl
  have ha0 : 0 < (c:ℝ)*ℓ := mul_pos hc' hℓ
  have hab : (c:ℝ)*ℓ ≤ r*ℓ := mul_le_mul_of_nonneg_right hcr' hℓ.le
  have hcl : (c:ℝ)*lo ≤ c*ℓ := mul_le_mul_of_nonneg_left hl hc'.le
  have ta : Tier ((c:ℝ)*ℓ) w.E := tier_of tier (by push_cast; exact hcl)
  have E0 := ta.pos.2
  have core := lower_core h (Real.exp (r*ℓ)) (Real.exp (c*ℓ)) (c*ℓ) (r*ℓ) w.E ta hab le_rfl
    (Real.exp_le_exp.mpr hab) le_rfl
  have lam : Real.log ((r:ℝ)*ℓ) - Real.log ((c:ℝ)*ℓ) ≤ w.lam := by
    rw [← Real.log_div (ne_of_gt (ha0.trans_le hab)) ha0.ne']
    have hba : (r:ℝ)*ℓ/(c*ℓ) = (r:ℝ)/c := by field_simp
    rw [hba, Real.log_le_iff_le_exp (div_pos (hc'.trans_le hcr') hc'), div_le_iff₀ hc']
    have e := exp_lo w.lp w.lam
    have h1 : (r:ℝ) ≤ c * ((expPoint w.lp w.lam).lo : ℝ) := by exact_mod_cast hlam
    nlinarith
  have infl : Real.exp ((c:ℝ)*ℓ)/(Real.exp ((c:ℝ)*ℓ)-1) ≤ w.infl := by
    apply infl_le hy1 _ hyI
    have e := exp_lo 16 (c*lo)
    push_cast at e
    exact e.trans (Real.exp_le_exp.mpr hcl)
  set ε : ℝ := (w.E:ℝ)/((c:ℝ)*lo)^3 with hε
  have epsb : (w.E:ℝ)/((c:ℝ)*ℓ)^3 ≤ ε :=
    div_le_div_of_nonneg_left E0 (by positivity) (pow_le_pow_left₀ (by positivity) hcl 3)
  have Lreal0 := loss_nonneg ha0 hab
  have lam0 : 0 ≤ Real.log ((r:ℝ)*ℓ) - Real.log ((c:ℝ)*ℓ) := by
    have := Real.log_le_log ha0 hab; linarith
  have e0 : 0 ≤ (w.E:ℝ)/((c:ℝ)*ℓ)^3 := div_nonneg E0 (by positivity)
  have Lq : (r:ℝ)*ℓ*(Real.log ((r:ℝ)*ℓ) - Real.log ((c:ℝ)*ℓ)) - ((r:ℝ)*ℓ - c*ℓ) +
      ((r:ℝ)*ℓ - c*ℓ)*((w.E:ℝ)/((c:ℝ)*ℓ)^3) +
      1.48*(Real.log ((r:ℝ)*ℓ) - Real.log ((c:ℝ)*ℓ) + (w.E:ℝ)/((c:ℝ)*ℓ)^3) ≤
      ℓ*((r:ℝ)*w.lam - (r-c) + (r-c)*ε) + 1.48*((w.lam:ℝ) + ε) := by
    have t1 := mul_le_mul_of_nonneg_left lam (mul_pos (hc'.trans_le hcr') hℓ).le
    have t2 := mul_le_mul_of_nonneg_left epsb (sub_nonneg.mpr hab)
    nlinarith
  have Lnn : 0 ≤ (r:ℝ)*ℓ*(Real.log ((r:ℝ)*ℓ) - Real.log ((c:ℝ)*ℓ)) - ((r:ℝ)*ℓ - c*ℓ) +
      ((r:ℝ)*ℓ - c*ℓ)*((w.E:ℝ)/((c:ℝ)*ℓ)^3) +
      1.48*(Real.log ((r:ℝ)*ℓ) - Real.log ((c:ℝ)*ℓ) + (w.E:ℝ)/((c:ℝ)*ℓ)^3) := by
    have : 0 ≤ ((r:ℝ)*ℓ - c*ℓ)*((w.E:ℝ)/((c:ℝ)*ℓ)^3) := mul_nonneg (sub_nonneg.mpr hab) e0
    nlinarith
  have hI0 : (0:ℝ) ≤ w.infl := (zero_le_one.trans (inflate_ge ha0)).trans infl
  have step := (mul_le_mul_of_nonneg_right infl Lnn).trans (mul_le_mul_of_nonneg_left Lq hI0)
  have fl := floor_sound floor (le_trans hc.le hcr) hlo'.le hl
  have key : (slabG r c lo w : ℝ)*ℓ + slabD r c lo w =
      (r:ℝ)*ℓ + w.X - w.infl*(ℓ*((r:ℝ)*w.lam - (r-c) + (r-c)*ε) + 1.48*((w.lam:ℝ) + ε)) := by
    unfold slabG slabD
    rw [hε]
    push_cast
    ring
  rw [key]
  linarith [core, step, fl]

/-- **Q5 (B1'), full support** (`c = r`): the floor alone, `rℓ + X ≤ G(e^{rℓ})` for `ℓ ≥ lo ≥ 0`
(the engine's `gram(r,r,ell)` branch; no prime subtraction). -/
theorem slab_full (r lo X eps : ℚ) (h : FloorOK r lo X eps) (hr : 0 ≤ r) (hlo : 0 ≤ lo) (ℓ : ℝ)
    (hl : (lo:ℝ) ≤ ℓ) :
    (r:ℝ)*ℓ + X ≤ gram (gramSupport (Real.exp (r*ℓ)) (Real.exp (r*ℓ))) :=
  floor_sound h hr (by exact_mod_cast hlo) hl

/-! ### 2. Integer radius (S9) -/

structure NatWit where
  lp : ℕ
  a : ℚ
  b : ℚ
  bl : ℚ
  lam : ℚ
  E : ℚ
  infl : ℚ

def NatOK (R : ℕ) (w : NatWit) : Prop :=
  0 < w.a ∧ w.a ≤ w.b ∧ TierQ w.a w.E ∧
  (R:ℚ) ≤ (expPoint 16 w.b).lo ∧ (expPoint 16 w.bl).hi ≤ R ∧
  w.b ≤ w.a * (expPoint w.lp w.lam).lo ∧
  1 < (expPoint 16 w.a).lo ∧ (expPoint 16 w.a).lo ≤ w.infl * ((expPoint 16 w.a).lo - 1) ∧
  0 ≤ w.b*w.lam - (w.b-w.a) ∧ 1 ≤ R

instance (R : ℕ) (w : NatWit) : Decidable (NatOK R w) := by unfold NatOK; infer_instance

/-- Lower bound with an arbitrary full-Gram floor `X` (`log R + X ≤ G(R)`). -/
def natLowerX (X : ℚ) (w : NatWit) : ℚ :=
  w.bl + X - w.infl*(w.b*w.lam - (w.b-w.a) + (w.b-w.a)*(w.E/w.a^3) +
    (37/25)*(w.lam + w.E/w.a^3))

def natTwiceX (X : ℚ) (w : NatWit) : ℚ :=
  w.bl + X - w.infl*(w.lam + w.E/w.a^3)

/-- With K3's floor `bonus3` (`gramBound3`). -/
def natLower (R : ℕ) (w : NatWit) : ℚ := natLowerX (LegendreP2.Proofs.K3.GramK3.bonus3 R) w
def natTwice (R : ℕ) (w : NatWit) : ℚ := natTwiceX (LegendreP2.Proofs.K3.GramK3.bonus3 R) w

private theorem nat_common {R : ℕ} {w : NatWit} (ok : NatOK R w) :
    Tier (w.a:ℝ) w.E ∧ Real.log R ≤ w.b ∧ (w.bl:ℝ) ≤ Real.log R ∧
      Real.log w.b - Real.log w.a ≤ w.lam ∧ Real.exp w.a/(Real.exp w.a-1) ≤ w.infl ∧
      0 < (w.a:ℝ) ∧ (w.a:ℝ) ≤ w.b ∧ (1:ℝ) ≤ R := by
  obtain ⟨ha, hab, tier, hRb, hbl, hlam, hy1, hyI, _, hR1⟩ := ok
  have ha' : (0:ℝ) < w.a := by exact_mod_cast ha
  have hab' : (w.a:ℝ) ≤ w.b := by exact_mod_cast hab
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR1
  refine ⟨tier_of tier le_rfl, ?_, ?_, ?_, infl_le hy1 (exp_lo 16 w.a) hyI, ha', hab', hR'⟩
  · rw [Real.log_le_iff_le_exp (by linarith)]
    have h1 : ((R:ℚ):ℝ) ≤ ((expPoint 16 w.b).lo : ℝ) := by exact_mod_cast hRb
    push_cast at h1
    exact h1.trans (exp_lo 16 w.b)
  · rw [Real.le_log_iff_exp_le (by linarith)]
    have h1 : ((expPoint 16 w.bl).hi : ℝ) ≤ ((R:ℚ):ℝ) := by exact_mod_cast hbl
    push_cast at h1
    exact (exp_hi 16 w.bl).trans h1
  · rw [← Real.log_div (by linarith) ha'.ne', Real.log_le_iff_le_exp (div_pos (by linarith) ha'),
      div_le_iff₀ ha']
    have h1 : (w.b:ℝ) ≤ w.a * ((expPoint w.lp w.lam).lo : ℝ) := by exact_mod_cast hlam
    nlinarith [exp_lo w.lp w.lam]

/-- **Q5 (B2).** Integer radius, any real cut `C ≥ eᵃ` (if `C ≥ R` the support is full). -/
theorem nat_lower_gen (h : PrimeEstimates) (R : ℕ) (w : NatWit) (ok : NatOK R w) (X : ℚ)
    (hX : Real.log R + X ≤ gram (gramSupport (R:ℝ) R)) (C : ℝ) (hC : Real.exp w.a ≤ C) :
    (natLowerX X w : ℝ) ≤ gram (gramSupport (R:ℝ) C) := by
  obtain ⟨ta, hRb, hbl, lam, infl, ha0, hab, hR1⟩ := nat_common ok
  have loss0 := ok.2.2.2.2.2.2.2.2.1
  have E0 := ta.pos.2
  have fl := hX
  have Lnn : 0 ≤ (w.b:ℝ)*(Real.log w.b - Real.log w.a) - (w.b-w.a) + (w.b-w.a)*(w.E/(w.a:ℝ)^3) +
      1.48*(Real.log w.b - Real.log w.a + w.E/(w.a:ℝ)^3) := by
    have := loss_nonneg ha0 hab
    have : 0 ≤ ((w.b:ℝ)-w.a)*(w.E/(w.a:ℝ)^3) := mul_nonneg (sub_nonneg.mpr hab) (div_nonneg E0 (by positivity))
    have : 0 ≤ Real.log w.b - Real.log w.a := by have := Real.log_le_log ha0 hab; linarith
    have : 0 ≤ (w.E:ℝ)/(w.a:ℝ)^3 := div_nonneg E0 (by positivity)
    nlinarith
  have Lq : (w.b:ℝ)*(Real.log w.b - Real.log w.a) - (w.b-w.a) + (w.b-w.a)*(w.E/(w.a:ℝ)^3) +
      1.48*(Real.log w.b - Real.log w.a + w.E/(w.a:ℝ)^3) ≤
      (w.b:ℝ)*w.lam - (w.b-w.a) + (w.b-w.a)*(w.E/(w.a:ℝ)^3) + 1.48*((w.lam:ℝ) + w.E/(w.a:ℝ)^3) := by
    have := mul_le_mul_of_nonneg_left lam (ha0.trans_le hab).le
    nlinarith
  have hI0 : (0:ℝ) ≤ w.infl := (zero_le_one.trans (inflate_ge ha0)).trans infl
  have step := (mul_le_mul_of_nonneg_right infl Lnn).trans (mul_le_mul_of_nonneg_left Lq hI0)
  have Lq0 : 0 ≤ (w.b:ℝ)*w.lam - (w.b-w.a) + (w.b-w.a)*(w.E/(w.a:ℝ)^3) +
      1.48*((w.lam:ℝ) + w.E/(w.a:ℝ)^3) := Lnn.trans Lq
  have target : (natLowerX X w : ℝ) = w.bl + (X:ℝ) - w.infl *
      ((w.b:ℝ)*w.lam - (w.b-w.a) + (w.b-w.a)*(w.E/(w.a:ℝ)^3) + 1.48*((w.lam:ℝ) + w.E/(w.a:ℝ)^3)) := by
    unfold natLowerX; push_cast; ring
  rw [target]
  rcases le_or_gt (R:ℝ) C with hRC | hRC
  · -- full support
    have eq : gramSupport (R:ℝ) C = gramSupport (R:ℝ) R := by
      ext d
      simp only [gramSupport, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2, h3, _⟩
        exact ⟨h1, h2, h3, fun p hp => lt_of_le_of_lt
          (by exact_mod_cast Nat.le_of_mem_primeFactors hp) (Nat.lt_ceil.mp h1)⟩
      · rintro ⟨h1, h2, h3, _⟩
        exact ⟨h1, h2, h3, fun p hp => (lt_of_le_of_lt
          (by exact_mod_cast Nat.le_of_mem_primeFactors hp) (Nat.lt_ceil.mp h1)).trans_le hRC⟩
    rw [eq]
    nlinarith [mul_nonneg hI0 Lq0]
  · have hRe : (R:ℝ) ≤ Real.exp w.b := by
      rw [← Real.log_le_iff_le_exp (by linarith)]; exact hRb
    have core := lower_core h R C w.a w.b w.E ta hab hC hRC.le hRe
    linarith

/-- **Q5 (B2').** Integer radius with `R ≤ 2eᵃ ≤ 2C`: only the cofactor 1 is removed. -/
theorem nat_twice_gen (h : PrimeEstimates) (R : ℕ) (w : NatWit) (ok : NatOK R w)
    (h2 : (R:ℚ) ≤ 2*(expPoint 16 w.a).lo) (X : ℚ)
    (hX : Real.log R + X ≤ gram (gramSupport (R:ℝ) R)) (C : ℝ) (hC : Real.exp w.a ≤ C) :
    (natTwiceX X w : ℝ) ≤ gram (gramSupport (R:ℝ) C) := by
  obtain ⟨ta, hRb, hbl, lam, infl, ha0, hab, hR1⟩ := nat_common ok
  have E0 := ta.pos.2
  have fl := hX
  have hI0 : (0:ℝ) ≤ w.infl := (zero_le_one.trans (inflate_ge ha0)).trans infl
  have Lnn : 0 ≤ Real.log w.b - Real.log w.a + w.E/(w.a:ℝ)^3 := by
    have := Real.log_le_log ha0 hab
    have : 0 ≤ (w.E:ℝ)/(w.a:ℝ)^3 := div_nonneg E0 (by positivity)
    linarith
  have Lq : Real.log w.b - Real.log w.a + w.E/(w.a:ℝ)^3 ≤ (w.lam:ℝ) + w.E/(w.a:ℝ)^3 := by linarith
  have step := (mul_le_mul_of_nonneg_right infl Lnn).trans (mul_le_mul_of_nonneg_left Lq hI0)
  have target : (natTwiceX X w : ℝ) = w.bl + (X:ℝ) -
      w.infl * ((w.lam:ℝ) + w.E/(w.a:ℝ)^3) := by
    unfold natTwiceX; push_cast; ring
  rw [target]
  rcases le_or_gt (R:ℝ) C with hRC | hRC
  · have eq : gramSupport (R:ℝ) C = gramSupport (R:ℝ) R := by
      ext d
      simp only [gramSupport, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2, h3, _⟩
        exact ⟨h1, h2, h3, fun p hp => lt_of_le_of_lt
          (by exact_mod_cast Nat.le_of_mem_primeFactors hp) (Nat.lt_ceil.mp h1)⟩
      · rintro ⟨h1, h2, h3, _⟩
        exact ⟨h1, h2, h3, fun p hp => (lt_of_le_of_lt
          (by exact_mod_cast Nat.le_of_mem_primeFactors hp) (Nat.lt_ceil.mp h1)).trans_le hRC⟩
    rw [eq]
    nlinarith [mul_nonneg hI0 (Lnn.trans Lq)]
  · have hRe : (R:ℝ) ≤ Real.exp w.b := by
      rw [← Real.log_le_iff_le_exp (by linarith)]; exact hRb
    have h2' : (R:ℝ) ≤ 2*C := by
      have e := exp_lo 16 w.a
      have h2r : ((R:ℚ):ℝ) ≤ ((2*(expPoint 16 w.a).lo : ℚ) : ℝ) := by exact_mod_cast h2
      push_cast at h2r
      linarith
    have core := twice_lower h R C w.a w.b w.E ta hab hC hRe h2'
    linarith

/-- **Q5 (B2).** Integer radius, K3 floor: `natLower R w ≤ G(R,C)` for every real `C ≥ eᵃ`. -/
theorem nat_lower (h : PrimeEstimates) (R : ℕ) (w : NatWit) (ok : NatOK R w) (C : ℝ)
    (hC : Real.exp w.a ≤ C) :
    (natLower R w : ℝ) ≤ gram (gramSupport (R:ℝ) C) :=
  nat_lower_gen h R w ok _ (LegendreP2.Proofs.K3.GramK3.gramBound3 R ok.2.2.2.2.2.2.2.2.2) C hC

/-- **Q5 (B2').** Integer radius, `R ≤ 2eᵃ`, K3 floor. -/
theorem nat_twice (h : PrimeEstimates) (R : ℕ) (w : NatWit) (ok : NatOK R w)
    (h2 : (R:ℚ) ≤ 2*(expPoint 16 w.a).lo) (C : ℝ) (hC : Real.exp w.a ≤ C) :
    (natTwice R w : ℝ) ≤ gram (gramSupport (R:ℝ) C) :=
  nat_twice_gen h R w ok h2 _ (LegendreP2.Proofs.K3.GramK3.gramBound3 R ok.2.2.2.2.2.2.2.2.2) C hC

/-! ### 3. Upper bounds -/

structure UpWit where
  lp : ℕ
  a : ℚ
  b : ℚ
  bh : ℚ
  mu : ℚ
  E : ℚ

def UpOK (w : UpWit) : Prop :=
  0 < w.a ∧ w.a ≤ w.b ∧ TierQ w.a w.E ∧ w.a * (expPoint w.lp w.mu).hi ≤ w.b

instance (w : UpWit) : Decidable (UpOK w) := by unfold UpOK; infer_instance

def upperQ (w : UpWit) : ℚ :=
  w.bh + 37/25 - (w.b*w.mu - (w.b-w.a) - (w.b-w.a)*(w.E/w.a^3))
def upperTwiceQ (w : UpWit) : ℚ := w.bh + 37/25 - (w.mu - w.E/w.a^3)

private theorem up_common {w : UpWit} (ok : UpOK w) :
    Tier (w.a:ℝ) w.E ∧ (w.mu:ℝ) ≤ Real.log w.b - Real.log w.a ∧ 0 < (w.a:ℝ) ∧ (w.a:ℝ) ≤ w.b := by
  obtain ⟨ha, hab, tier, hmu⟩ := ok
  have ha' : (0:ℝ) < w.a := by exact_mod_cast ha
  have hab' : (w.a:ℝ) ≤ w.b := by exact_mod_cast hab
  refine ⟨tier_of tier le_rfl, ?_, ha', hab'⟩
  rw [← Real.log_div (by linarith) ha'.ne', Real.le_log_iff_exp_le (div_pos (by linarith) ha'),
    le_div_iff₀ ha']
  have h1 : (w.a:ℝ) * ((expPoint w.lp w.mu).hi : ℝ) ≤ w.b := by exact_mod_cast hmu
  nlinarith [exp_hi w.lp w.mu]

/-- **Q5 (B3).** Upper bound, `C ≤ eᵃ`, `eᵇ ≤ R ≤ C²`, `log R ≤ bh`. -/
theorem upper (h : PrimeEstimates) (w : UpWit) (ok : UpOK w) (R C : ℝ) (hc1 : 1 < C)
    (hC : C ≤ Real.exp w.a) (hR : Real.exp w.b ≤ R) (hsq : R ≤ C^2) (hbh : Real.log R ≤ w.bh) :
    gram (gramSupport R C) ≤ (upperQ w : ℝ) := by
  obtain ⟨ta, hmu, ha0, hab⟩ := up_common ok
  have core := upper_core h R C w.a w.b w.E ta hab hC hR hsq hc1
  have full := (G13.full_gram R (by linarith [Real.one_le_exp (show (0:ℝ) ≤ w.b by linarith)])).2.1
  have t := mul_le_mul_of_nonneg_left hmu (ha0.trans_le hab).le
  unfold upperQ
  push_cast
  nlinarith

/-- **Q5 (B3').** Upper bound, `C ≤ eᵃ`, `eᵇ ≤ R ≤ 2C`, `log R ≤ bh`. -/
theorem upper_twice (h : PrimeEstimates) (w : UpWit) (ok : UpOK w) (R C : ℝ) (hc1 : 1 < C)
    (hC : C ≤ Real.exp w.a) (hR : Real.exp w.b ≤ R) (h2 : R ≤ 2*C) (hbh : Real.log R ≤ w.bh) :
    gram (gramSupport R C) ≤ (upperTwiceQ w : ℝ) := by
  obtain ⟨ta, hmu, ha0, hab⟩ := up_common ok
  have core := twice_upper h R C w.a w.b w.E ta hab hC hR h2 hc1
  have full := (G13.full_gram R (by linarith [Real.one_le_exp (show (0:ℝ) ≤ w.b by linarith)])).2.1
  unfold upperTwiceQ
  push_cast
  linarith

end LegendreP2.Proofs.Q5.RestrictedCheck
