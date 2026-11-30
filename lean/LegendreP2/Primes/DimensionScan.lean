import LegendreP2.Primes.Product
import LegendreP2.Primes.FiniteMask
import LegendreP2.Primes.FiniteProduct
import LegendreP2.Primes.FiniteLog

/-! P4, finite part of L0b §3. Each cell (a,b] carries the product just
after each integer endpoint, two log bounds, and a cap on all earlier
logarithm-times-product values. Strict prime cutoffs are retained at b. -/
namespace LegendreP2.Primes
namespace DimensionScan

abbrev Q : ℕ := 1125899906842624
abbrev L : ℕ := 10000000

structure Point where
  n : ℕ
  k : ℕ
  ll : ℕ
  lu : ℕ
  vl : ℕ
  vu : ℕ
  cap : ℕ
  deriving DecidableEq

def logOK (s : Point) : Bool :=
  let y := (s.n : ℚ)/2^s.k
  let v := scaledLogBounds s.k 12 y
  decide (1 ≤ y ∧ (s.ll : ℚ)/L ≤ v.1 ∧ v.2 ≤ (s.lu : ℚ)/L)

def stepOK (s z : Point) : Bool :=
  logOK z && decide (s.n < z.n ∧ z.n ≤ 2278383 ∧
    productBlock 1510 bridgeMask (s.n+1) (s.vl,s.vu) (z.n-s.n) = (z.vl,z.vu) ∧
    s.cap ≤ z.cap ∧ s.vu*z.lu ≤ z.cap ∧
    (z.n < 100000 ∨ z.cap*100000 < 100028*(z.vl*s.ll)) ∧
    (z.n < 350000 ∨ z.cap*100000 < 100027*(z.vl*s.ll)))

theorem logOK_sound {s : Point} (hs : logOK s) :
    (s.ll : ℝ) ≤ L*Real.log s.n ∧ L*Real.log s.n ≤ (s.lu : ℝ) := by
  simp only [logOK, decide_eq_true_eq] at hs
  obtain ⟨hy,hl,hu⟩ := hs
  have h := scaledLogBounds_correct s.k 12 ((s.n : ℚ)/2^s.k) hy
  have e : (2 : ℝ)^s.k * ((((s.n : ℚ)/2^s.k : ℚ)) : ℝ) = s.n := by push_cast; field_simp
  rw [e] at h
  have h₁ := (show (((s.ll : ℚ)/L : ℚ) : ℝ) ≤ _ by exact_mod_cast hl).trans h.1
  have h₂ := h.2.trans (show _ ≤ (((s.lu : ℚ)/L : ℚ) : ℝ) by exact_mod_cast hu)
  push_cast at h₁ h₂
  change (s.ll : ℝ) ≤ 10000000 * Real.log s.n ∧ 10000000 * Real.log s.n ≤ s.lu
  constructor <;> linarith only [h₁,h₂]

noncomputable def mass (x : ℝ) : ℝ := (L * Real.log x) * (Q * V x)

def LocalDim (n t k : ℕ) : Prop := ∀ u v : ℝ, 3 ≤ u → u ≤ v → (t : ℝ) ≤ v →
  v ≤ n → mass u * 100000 < (k : ℝ) * mass v

structure Valid (s : Point) : Prop where
  three : 3 ≤ s.n
  loglo : (s.ll : ℝ) ≤ L*Real.log s.n
  prodlo : (s.vl : ℝ) ≤ Q*V ((s.n+1 : ℕ) : ℝ)
  prodhi : Q*V ((s.n+1 : ℕ) : ℝ) ≤ (s.vu : ℝ)
  past : ∀ x : ℝ, 3 ≤ x → x ≤ s.n → mass x ≤ (s.cap : ℝ)
  dim100 : LocalDim s.n 100000 100028
  dim350 : LocalDim s.n 350000 100027

private theorem V_nat_anti {a b : ℕ} (h : a ≤ b) : V (b : ℝ) ≤ V (a : ℝ) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [V_nat_add]
  apply mul_le_of_le_one_right (V_pos _).le
  calc
    _ ≤ ∏ _i ∈ Finset.range d, (1 : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        split_ifs with hp
        · have h₁ : (1 : ℝ) ≤ (a+i : ℕ) := by exact_mod_cast hp.one_le
          exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h₁)
        · norm_num
      · intro i hi
        split_ifs <;> first | exact le_rfl | exact sub_le_self _ (by positivity)
    _ = _ := by simp

private theorem step_dim {s z : Point} {t k : ℕ}
    (past : ∀ x : ℝ, 3 ≤ x → x ≤ z.n → mass x ≤ z.cap)
    (lower : ∀ x : ℝ, (s.n : ℝ) < x → x ≤ z.n → (z.vl : ℝ) * s.ll ≤ mass x)
    (old : LocalDim s.n t k)
    (row : z.n < t ∨ z.cap*100000 < k*(z.vl*s.ll)) : LocalDim z.n t k := by
  intro u v hu huv ht hv
  rcases le_or_gt v (s.n : ℝ) with hs | hs
  · exact old u v hu huv ht hs
  rcases row with hr | hr
  · have hh : (z.n : ℝ) < t := by exact_mod_cast hr
    linarith
  have up := past u hu (huv.trans hv)
  have low := lower v hs hv
  have hr' : (z.cap : ℝ)*100000 < (k : ℝ)*((z.vl : ℝ)*s.ll) := by exact_mod_cast hr
  exact (mul_le_mul_of_nonneg_right up (by norm_num)).trans_lt
    (hr'.trans_le (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg k)))

theorem step_sound {s z : Point} (hs : Valid s) (hok : stepOK s z) : Valid z := by
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hl,hz,hT,hprod,hm,hu,hd₁,hd₂⟩ := hok
  obtain ⟨hl₁,hl₂⟩ := logOK_sound hl
  have hi := productBlock_correct (b := 1510) (a := s.n+1) (n := z.n-s.n) (by decide)
    (by omega) (s.vl,s.vu) (Q*V ((s.n+1 : ℕ) : ℝ)) hs.prodlo hs.prodhi
  dsimp only at hi
  rw [bridgeMask_eq,hprod] at hi
  have he := V_nat_add (s.n+1) (z.n-s.n)
  have hidx : s.n+1+(z.n-s.n) = z.n+1 := by omega
  rw [hidx] at he
  rw [mul_assoc, ← he] at hi
  have h3 : 3 ≤ s.n := hs.three
  have hpos : (0 : ℝ) < s.n := by exact_mod_cast (show 0 < s.n by omega)
  have cell (x : ℝ) (ha : (s.n : ℝ) < x) (hb : x ≤ z.n) :
      (z.vl : ℝ)*s.ll ≤ mass x ∧ mass x ≤ (s.vu : ℝ)*z.lu := by
    have lx := (Real.log_le_log hpos ha.le)
    have ux := Real.log_le_log (hpos.trans ha) hb
    have h3s : (3 : ℝ) ≤ s.n := by exact_mod_cast h3
    have xp := Real.log_nonneg (show 1 ≤ x by linarith only [h3s,ha])
    have lo := hs.loglo.trans (mul_le_mul_of_nonneg_left lx (by positivity : (0 : ℝ) ≤ L))
    have up := (mul_le_mul_of_nonneg_left ux (by positivity : (0 : ℝ) ≤ L)).trans hl₂
    have Vup := V_nat_anti (show s.n+1 ≤ ⌈x⌉₊ from Nat.lt_ceil.mpr ha)
    have Vlo := V_nat_anti (show ⌈x⌉₊ ≤ z.n+1 from (Nat.ceil_le.mpr hb).trans (by omega))
    rw [V_ceil] at Vup Vlo
    have p₁ := hi.1.trans (mul_le_mul_of_nonneg_left Vlo (by positivity : (0 : ℝ) ≤ Q))
    have p₂ := (mul_le_mul_of_nonneg_left Vup (by positivity : (0 : ℝ) ≤ Q)).trans hs.prodhi
    unfold mass
    rw [mul_comm (L * Real.log x)]
    exact ⟨mul_le_mul p₁ lo (Nat.cast_nonneg _) (by positivity [V_pos x]),
      mul_le_mul p₂ up (by positivity) (Nat.cast_nonneg _)⟩
  have past (x : ℝ) (h3x : 3 ≤ x) (hx : x ≤ z.n) : mass x ≤ (z.cap : ℝ) := by
    rcases le_or_gt x (s.n : ℝ) with h | h
    · exact (hs.past x h3x h).trans (by exact_mod_cast hm)
    · exact (cell x h hx).2.trans (by exact_mod_cast hu)
  exact ⟨by omega,hl₁,hi.1,hi.2,past,
    step_dim past (fun x ha hb => (cell x ha hb).1) hs.dim100 hd₁,
    step_dim past (fun x ha hb => (cell x ha hb).1) hs.dim350 hd₂⟩

def chainOK (a : Point) : List Point → Point → Bool
  | [], z => decide (a = z)
  | b::bs, z => stepOK a b && chainOK b bs z

theorem chain_sound {a z : Point} (bs : List Point) (ha : Valid a)
    (hc : chainOK a bs z) : Valid z := by
  induction bs generalizing a with
  | nil =>
    have h : a = z := of_decide_eq_true hc
    exact h ▸ ha
  | cons b bs ih =>
    simp only [chainOK, Bool.and_eq_true] at hc
    exact ih (step_sound ha hc.1) hc.2

def initial : Point :=
  ⟨3,1,10986120,10986124,375299968947541,375299968947542,6184637994080757874688⟩

theorem initial_valid : Valid initial := by
  have logh := logOK_sound (s := initial) (by decide +kernel)
  have V₃ : V 3 = 1/2 := by norm_num [V,primesLT,primesLE,Finset.prod_filter,Finset.prod_range_succ]
  have V₄ : V 4 = 1/3 := by norm_num [V,primesLT,primesLE,Finset.prod_filter,Finset.prod_range_succ]
  have logU : (L : ℝ)*Real.log 3 ≤ 10986124 := logh.2
  refine ⟨by decide,logh.1,?_,?_,?_,?_,?_⟩
  · change (375299968947541 : ℝ) ≤ Q*V 4
    rw [V₄]; norm_num
  · change Q*V 4 ≤ (375299968947542 : ℝ)
    rw [V₄]; norm_num
  · intro x hx hx'
    have e : x = 3 := le_antisymm hx' hx
    subst x
    change ((L : ℝ)*Real.log 3)*(Q*V 3) ≤ 6184637994080757874688
    rw [V₃]
    norm_num only [L,Q,Nat.cast_ofNat] at logU ⊢
    linarith only [logU]
  · intro u v _ _ hv hv'
    change v ≤ (3 : ℝ) at hv'
    norm_num at hv
    linarith
  · intro u v _ _ hv hv'
    change v ≤ (3 : ℝ) at hv'
    norm_num at hv
    linarith

theorem finiteDim_of_local {t k : ℕ} (h : LocalDim 2278383 t k) :
    finiteDimension (t : ℝ) ((k : ℝ)/100000) := by
  intro u v hu huv ht hv
  have hr := h u v hu huv ht (by exact_mod_cast hv.le)
  unfold mass at hr
  norm_num only [L,Q,Nat.cast_ofNat] at hr
  have hg : Real.log u * V u < (k : ℝ)/100000 * (Real.log v * V v) := by
    linarith only [hr]
  unfold productNorm
  have he := mul_lt_mul_of_pos_left hg (Real.exp_pos Real.eulerMascheroniConstant)
  linarith only [he]

theorem maximum_of_cap {s : Point} (hs : Valid s) (ht : s.n = 2278383)
    (hc : s.cap*178110 ≤ Q*L*100000)
    (hγ : Real.exp Real.eulerMascheroniConstant ≤ 178110/100000) : finiteMaximum := by
  intro u hu hT
  have hh := hs.past u hu (by rw [ht]; exact_mod_cast hT.le)
  have hcr : (s.cap : ℝ)*178110 ≤ (Q:ℝ)*L*100000 := by exact_mod_cast hc
  norm_num only [L,Q,Nat.cast_ofNat] at hcr
  have hpos := Real.log_nonneg (show 1 ≤ u by linarith)
  have hp := V_pos u
  have up : Real.log u * V u ≤ 100000/178110 := by
    dsimp [mass] at hh
    linarith only [hh,hcr]
  have hr := mul_le_mul hγ up (mul_nonneg hpos hp.le) (by norm_num)
  unfold productNorm
  linarith

end DimensionScan
end LegendreP2.Primes
