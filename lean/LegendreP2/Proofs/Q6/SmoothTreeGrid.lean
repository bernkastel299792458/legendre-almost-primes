import LegendreP2.Proofs.Q6.SmoothBlocks
import LegendreP2.Proofs.H28.FreqOddBox
import LegendreP2.Proofs.G17.B1
import LegendreP2.Proofs.G18.B2Full
import LegendreP2.Proofs.G18.B3a
import LegendreP2.Proofs.G18.B4b
import LegendreP2.Proofs.G19.Weighted
import LegendreP2.Proofs.G19.Spacing
import LegendreP2.Proofs.G20.HardFourier
import LegendreP2.Proofs.G20.OriginalHard
import LegendreP2.Interval.Tactic

/-! Q6 · F-ROS with a trapezoidal window: the spatial layer.

S2 PRIME / S8 CERT_S8 §1. The dyadic box cover of (exterior prime, reduced odd modulus) and the
reweighted frequency majorant of every box are *δ-independent*: they are exactly those of the
hard checker (H28 `oddGridAt`: `G28.oddDyadic_partition`, `G28.oddDyadic_axes`,
`H28.oddBox_frequency_paid`, majorant on `[n²/2, n²/2+n]`). Only the scalar tariff changes:
the hard `Σ_{k≤K} fee·hardPrice + DC/(K+1)` becomes the G20 smooth tariff
`Σ'_{k≥1} fee(k)·smoothRate(k)` on the same grid, with no DC term.

`oddTreeGridSmooth` therefore reduces one δ>0 F-ROS window to the scalar inequality
`64·Σ|w| + treeSmoothCharge ≤ unitMass·oscillation` on the explicit dyadic grid; the summability
of every box series is proved here once for all parameters. -/

namespace LegendreP2.Proofs.Q6
open LegendreP2.Skeleton LegendreP2.Proofs.G28 LegendreP2.Proofs.H28 Finset
noncomputable section

theorem fourierAPI : FourierAPI :=
  ⟨G19.weightedSingle_bound G19.spacing_bound,
   G18.oddSingle_bound G18.oddPoisson_bound G18.oddStationary_bound,
   G20.hardFourier_bound G17.vaalerBound, G20.originalHard_bound G17.vaalerBound,
   G20.smoothFourier_bound⟩

/-- `smoothPrice` read off the four box corners. -/
def smoothRate (u₀ v₀ u₁ v₁ : ℝ) (k : ℕ) (l s : ℝ) : ℝ :=
  min 1 (min (Real.pi*k*l/(u₀*v₀)) (u₁*v₁/(Real.pi*k*s))) / (Real.pi*k)

theorem smoothPrice_eq (r : FourierBox) (k : ℕ) (l s : ℝ) :
    smoothPrice r k l s = smoothRate r.u₀ r.v₀ r.u₁ r.v₁ k l s := rfl

def treeModuli (z Y : ℝ) : Finset ℕ :=
  (oddModuli z).filter (fun d => 128 ≤ d ∧ oddAxisCoeff 463181 z Y d ≠ 0)

def treeIndices (Q : Finset ℕ) (T z Y : ℝ) : Finset (ℕ × ℕ) :=
  (Q.image (oddBin T)) ×ˢ ((treeModuli z Y).image (oddBin (0.10331*Y)))

/-- The H28 box fee (`gridFee`), orientation `outer` = primes on the outer Cauchy axis. -/
def treeFee (outer : Bool) (U V d L X H α : ℝ) (k : ℝ) : ℝ :=
  let η : ℝ := 33/128
  if outer then α*oddFrequencyRate U V d η η L (k*X) (k*(X+H))
  else α*oddFrequencyRate V U η d η L (k*X) (k*(X+H))

def treeSmoothTerm (outer : Bool) (U V d L α δ : ℝ) (n : ℕ) (k : ℕ) : ℝ :=
  treeFee outer U V d L ((n:ℝ)^2/2) n α (k+1) *
    smoothRate (U/2) (V/2) U V (k+1) ((1-δ)*n) (δ*n)

/-- The scalar F-ROS tariff for δ>0 on the occupied dyadic grid. -/
def treeSmoothCharge (Q : Finset ℕ) (x₁ z Y : ℝ) (outer : Bool) (d L α δ : ℝ) (n : ℕ) : ℝ :=
  ∑ ij ∈ treeIndices Q (Real.exp x₁) z Y,
    2 * ∑' k : ℕ, treeSmoothTerm outer (oddBoxTop (Real.exp x₁) ij.1)
      (oddBoxTop (0.10331*Y) ij.2) d L α δ n k

/-! ### Summability of every box series -/

private theorem rate_le_sqrt (U V a b η L X H K : ℝ) (hU : 0 < U) (hV : 0 < V)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 ≤ η) (hL : 0 ≤ L) (hX : 0 < X) (hH : 0 ≤ H)
    (hK : 1 ≤ K) :
    oddFrequencyRate U V a b η L (K*X) (K*(X+H)) ≤
      (Real.sqrt (a*η*b)*U*Real.sqrt V +
        b*Real.sqrt (a*(4 + 3/Real.pi*(1 + 12*(X+H)/(U^2*V))))*Real.sqrt U*V +
        Real.sqrt (a*b*L/(2*Real.pi))*(U*V)^(3/2 : ℝ)/Real.sqrt X +
        4*(2/Real.pi)^(1/4 : ℝ)*Real.sqrt a*b*U^(1/4 : ℝ)*V^(3/4 : ℝ)*(X+H)^(1/4 : ℝ)) *
      Real.sqrt K := by
  have K0 : 0 < K := by linarith
  have sK : 1 ≤ Real.sqrt K := Real.one_le_sqrt.mpr hK
  have c0 : 0 ≤ 12*(X+H)/(U^2*V) := by positivity
  set c := 12*(X+H)/(U^2*V) with hc
  have arg : 12*(K*(X+H))/(U^2*V) = K*c := by rw [hc]; ring
  -- P(K) ≤ K·(4+3/π(1+c))
  have logle : Real.log (2 + K*c) ≤ 1 + K*c := by
    have := Real.log_le_sub_one_of_pos (show 0 < 2 + K*c by positivity)
    linarith
  have Pk : 4 + 3/Real.pi*Real.log (2 + K*c) ≤ K*(4 + 3/Real.pi*(1+c)) := by
    have hpi : 0 < 3/Real.pi := by positivity
    have h1 : 3/Real.pi*Real.log (2 + K*c) ≤ 3/Real.pi*(1+K*c) :=
      mul_le_mul_of_nonneg_left logle hpi.le
    have h2 : 3/Real.pi*(1+K*c) ≤ K*(3/Real.pi*(1+c)) := by
      have : 1 + K*c ≤ K*(1+c) := by nlinarith
      calc 3/Real.pi*(1+K*c) ≤ 3/Real.pi*(K*(1+c)) := mul_le_mul_of_nonneg_left this hpi.le
        _ = K*(3/Real.pi*(1+c)) := by ring
    nlinarith
  have t2 : Real.sqrt (a*(4 + 3/Real.pi*Real.log (2 + K*c))) ≤
      Real.sqrt (a*(4 + 3/Real.pi*(1+c))) * Real.sqrt K := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    calc a*(4 + 3/Real.pi*Real.log (2 + K*c)) ≤ a*(K*(4 + 3/Real.pi*(1+c))) :=
          mul_le_mul_of_nonneg_left Pk ha
      _ = _ := by ring
  have t3 : 1/Real.sqrt (K*X) ≤ (1/Real.sqrt X) * Real.sqrt K := by
    rw [Real.sqrt_mul K0.le]
    have sX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
    have sK0 : 0 < Real.sqrt K := Real.sqrt_pos.mpr K0
    rw [div_le_iff₀ (mul_pos sK0 sX)]
    have : 1 ≤ Real.sqrt K * Real.sqrt K := by nlinarith
    calc (1:ℝ) ≤ Real.sqrt K * Real.sqrt K := this
      _ ≤ 1 / Real.sqrt X * Real.sqrt K * (Real.sqrt K * Real.sqrt X) := by
        rw [show 1 / Real.sqrt X * Real.sqrt K * (Real.sqrt K * Real.sqrt X) =
          Real.sqrt K * Real.sqrt K * (Real.sqrt X / Real.sqrt X) by ring, div_self sX.ne', mul_one]
  have t4 : (K*(X+H))^(1/4 : ℝ) ≤ (X+H)^(1/4 : ℝ) * Real.sqrt K := by
    rw [Real.mul_rpow K0.le (by positivity), mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
  unfold oddFrequencyRate
  simp only [arg]
  have e3 : Real.sqrt (a*b*L/(2*Real.pi))*(U*V)^(3/2 : ℝ)/Real.sqrt (K*X) =
      Real.sqrt (a*b*L/(2*Real.pi))*(U*V)^(3/2 : ℝ) * (1/Real.sqrt (K*X)) := by ring
  rw [e3]
  have A0 : 0 ≤ Real.sqrt (a*η*b)*U*Real.sqrt V := by positivity
  have B0 : 0 ≤ b*Real.sqrt U*V := by positivity
  have C0 : 0 ≤ Real.sqrt (a*b*L/(2*Real.pi))*(U*V)^(3/2 : ℝ) := by positivity
  have D0 : 0 ≤ 4*(2/Real.pi)^(1/4 : ℝ)*Real.sqrt a*b*U^(1/4 : ℝ)*V^(3/4 : ℝ) := by positivity
  have p1 : Real.sqrt (a*η*b)*U*Real.sqrt V ≤ Real.sqrt (a*η*b)*U*Real.sqrt V * Real.sqrt K :=
    le_mul_of_one_le_right A0 sK
  have p2 := mul_le_mul_of_nonneg_left t2 B0
  have p3 := mul_le_mul_of_nonneg_left t3 C0
  have p4 := mul_le_mul_of_nonneg_left t4 D0
  calc _ = Real.sqrt (a*η*b)*U*Real.sqrt V +
        b*Real.sqrt U*V * Real.sqrt (a*(4 + 3/Real.pi*Real.log (2 + K*c))) +
        Real.sqrt (a*b*L/(2*Real.pi))*(U*V)^(3/2 : ℝ) * (1/Real.sqrt (K*X)) +
        4*(2/Real.pi)^(1/4 : ℝ)*Real.sqrt a*b*U^(1/4 : ℝ)*V^(3/4 : ℝ) * (K*(X+H))^(1/4 : ℝ) := by
          ring
    _ ≤ _ := by
      have := add_le_add (add_le_add (add_le_add p1 p2) p3) p4
      apply this.trans_eq
      ring

private theorem rate_exists (U V a b η L X H : ℝ) (hU : 0 < U) (hV : 0 < V)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 ≤ η) (hL : 0 ≤ L) (hX : 0 < X) (hH : 0 ≤ H) :
    ∃ C : ℝ, ∀ K : ℝ, 1 ≤ K →
      oddFrequencyRate U V a b η L (K*X) (K*(X+H)) ≤ C * Real.sqrt K :=
  ⟨_, fun K hK => rate_le_sqrt U V a b η L X H K hU hV ha hb hη hL hX hH hK⟩

theorem treeFee_nonneg (outer : Bool) (U V d L X H α : ℝ) (k : ℝ) (hU : 0 < U) (hV : 0 < V)
    (hd : 0 ≤ d) (hL : 0 ≤ L) (hX : 0 < X) (hH : 0 ≤ H) (hα : 0 ≤ α) (hk : 0 ≤ k) :
    0 ≤ treeFee outer U V d L X H α k := by
  unfold treeFee oddFrequencyRate
  cases outer <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> positivity

theorem smoothRate_nonneg (u₀ v₀ u₁ v₁ : ℝ) (k : ℕ) (l s : ℝ) (h0 : 0 < u₀*v₀)
    (h1 : 0 ≤ u₁*v₁) (hl : 0 ≤ l) (hs : 0 ≤ s) : 0 ≤ smoothRate u₀ v₀ u₁ v₁ k l s := by
  unfold smoothRate
  apply div_nonneg _ (by positivity)
  exact le_min zero_le_one (le_min (by positivity) (by positivity))

private theorem smoothRate_le (U V : ℝ) (k : ℕ) (l s : ℝ) (hU : 0 < U) (hV : 0 < V)
    (hk : 1 ≤ k) (hs : 0 < s) :
    smoothRate (U/2) (V/2) U V k l s ≤ U*V/(Real.pi^2*s) * (1/(k:ℝ)^2) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have p0 : 0 < Real.pi*k := by positivity
  unfold smoothRate
  rw [div_le_iff₀ p0]
  calc min 1 (min (Real.pi*k*l/((U/2)*(V/2))) (U*V/(Real.pi*k*s)))
      ≤ U*V/(Real.pi*k*s) := (min_le_right _ _).trans (min_le_right _ _)
    _ = U*V/(Real.pi^2*s) * (1/(k:ℝ)^2) * (Real.pi*k) := by field_simp

theorem treeSmoothTerm_summable (outer : Bool) (U V d L α δ : ℝ) (n : ℕ)
    (hU : 0 < U) (hV : 0 < V) (hd : 0 ≤ d) (hL : 0 ≤ L) (hα : 0 ≤ α) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hn : 1 ≤ n) : Summable (treeSmoothTerm outer U V d L α δ n) := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have X0 : (0:ℝ) < (n:ℝ)^2/2 := by positivity
  have s0 : 0 < δ*n := by positivity
  have l0 : 0 ≤ (1-δ)*n := mul_nonneg (by linarith) np.le
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ K : ℝ, 1 ≤ K →
      treeFee outer U V d L ((n:ℝ)^2/2) n α K ≤ α * (C * Real.sqrt K) := by
    cases outer
    · obtain ⟨C, hC⟩ := rate_exists V U (33/128) d (33/128) L ((n:ℝ)^2/2) n hV hU
        (by norm_num) hd (by norm_num) hL X0 np.le
      exact ⟨C, fun K hK => by
        simp only [treeFee, Bool.false_eq_true, ite_false]
        exact mul_le_mul_of_nonneg_left (hC K hK) hα⟩
    · obtain ⟨C, hC⟩ := rate_exists U V d (33/128) (33/128) L ((n:ℝ)^2/2) n hU hV
        hd (by norm_num) (by norm_num) hL X0 np.le
      exact ⟨C, fun K hK => by
        simp only [treeFee, ite_true]
        exact mul_le_mul_of_nonneg_left (hC K hK) hα⟩
  let D : ℝ := U*V/(Real.pi^2*(δ*n))
  have base : Summable (fun k : ℕ => 1 / ((k:ℝ)+1) ^ (3/2:ℝ)) := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2))
    simpa only [Nat.cast_add, Nat.cast_one] using h
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg
    (treeFee_nonneg outer U V d L _ _ α _ hU hV hd hL X0 np.le hα (by positivity))
    (smoothRate_nonneg _ _ _ _ _ _ _ (by positivity) (by positivity) l0 s0.le))
    _ (base.mul_left (α*C*D))
  intro k
  have K1 : (1:ℝ) ≤ (k:ℝ)+1 := by
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have Kp : (0:ℝ) < (k:ℝ)+1 := by linarith
  have fee := hC _ K1
  have rate := smoothRate_le U V (k+1) ((1-δ)*n) (δ*n) hU hV (by omega) s0
  have fee0 := treeFee_nonneg outer U V d L ((n:ℝ)^2/2) n α ((k:ℝ)+1) hU hV hd hL X0 np.le hα
    Kp.le
  have r0 := smoothRate_nonneg (U/2) (V/2) U V (k+1) ((1-δ)*n) (δ*n) (by positivity)
    (by positivity) l0 s0.le
  push_cast at rate ⊢
  calc treeFee outer U V d L ((n:ℝ)^2/2) n α ((k:ℝ)+1) *
        smoothRate (U/2) (V/2) U V (k+1) ((1-δ)*n) (δ*n)
      ≤ (α * (C * Real.sqrt ((k:ℝ)+1))) * (D * (1/((k:ℝ)+1)^2)) :=
        mul_le_mul fee rate r0 (fee0.trans fee)
    _ = α*C*D * (1/((k:ℝ)+1)^(3/2:ℝ)) := by
        have sq : Real.sqrt ((k:ℝ)+1) * Real.sqrt ((k:ℝ)+1) = (k:ℝ)+1 :=
          Real.mul_self_sqrt Kp.le
        have pw : ((k:ℝ)+1)^(3/2:ℝ) = ((k:ℝ)+1) * Real.sqrt ((k:ℝ)+1) := by
          rw [Real.sqrt_eq_rpow, show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add Kp,
            Real.rpow_one]
        have s0' : 0 < Real.sqrt ((k:ℝ)+1) := Real.sqrt_pos.mpr Kp
        rw [pw]
        field_simp
        rw [Real.sq_sqrt Kp.le]

/-! ### The spatial layer -/

private theorem oddLocation {U : ℝ} {n : ℕ} (hU : 0 ≤ U) (mem : n ∈ oddAxis U) :
    U/2 < n ∧ (n : ℝ) ≤ U := by
  obtain ⟨l,r⟩ := mem_Ioc.mp (mem_filter.mp mem).1
  exact ⟨(Nat.floor_lt (by positivity)).mp l, (Nat.le_floor_iff hU).mp r⟩

theorem majorant_swap {I J : Finset ℕ} {A B : ℕ → ℝ} {X H : ℝ} {fee : ℕ → ℝ}
    (h : FrequencyMajorant J I B A X H fee) : FrequencyMajorant I J A B X H fee := by
  intro k hk y hy a b ha hb
  have eq : singleSum I J a b (k*y) = singleSum J I b a (k*y) := by
    unfold singleSum
    rw [sum_comm]
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro i _
    rw [mul_comm (a i) (b j), mul_comm (i:ℝ) (j:ℝ)]
  rw [eq]
  exact h k hk y hy b a hb ha

/-- One δ>0 F-ROS window, reduced to the scalar smooth tariff on the occupied dyadic grid.
The geometric side conditions are those of the hard checker (H28 `oddGridAt`). -/
theorem oddTreeGridSmooth (h : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (r : BandRow) (j : OuterBlock) (lev cut : ℚ) (outer : Bool) (n : ℕ)
    (hn : 1 ≤ n) (hδ : 0 < (r.delta:ℝ)) (hδ2 : (r.delta:ℝ) ≤ 1/2) (x₀ x₁ y s L α : ℝ)
    (low : r.cut n j.lo = Real.exp x₀) (high : r.cut n j.hi = Real.exp x₁)
    (xy : x₀ ≤ x₁) (hy : 23 ≤ y) (y0 : y ≤ x₀)
    (hs : 23 ≤ s) (sl : s ≤ x₀ - Real.log 2) (hY : 100 ≤ r.cut n lev)
    (lengthQ : 1 + x₁ ≤ L) (lengthD : 1 + Real.log (0.10331*r.cut n lev) ≤ L)
    (pa : 0 < α) (aw : ∀ q ∈ blockPrimes r n j, |(r.kernel n).W-(r.kernel n).w q| ≤ α)
    (budget : (∑ q ∈ blockPrimes r n j, |(r.kernel n).W-(r.kernel n).w q|)*64 +
      treeSmoothCharge (blockPrimes r n j) x₁ (r.cut n cut) (r.cut n lev) outer
        (oddPrimeDensity x₀ x₁ s y) L α r.delta n ≤ r.unitMass n * j.oscillation) :
    (OuterKernel.oddTree lev cut 463181).paysOscillation r n j := by
  classical
  let Q := blockPrimes r n j
  let z := r.cut n cut
  let Y := r.cut n lev
  let T := Real.exp x₁
  let B := 0.10331*Y
  let M := treeModuli z Y
  let ids := treeIndices Q T z Y
  let U (ij : ℕ × ℕ) := oddBoxTop T ij.1
  let V (ij : ℕ × ℕ) := oddBoxTop B ij.2
  let I (ij : ℕ × ℕ) := oddFiber Q T ij.1
  let J (ij : ℕ × ℕ) := oddFiber M B ij.2
  let dens := oddPrimeDensity x₀ x₁ s y
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have qbound (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ Real.exp x₀ ≤ q ∧ (q:ℝ) < T := by
    obtain ⟨p, l⟩ := mem_filter.mp hq
    rw [high] at p
    rw [low] at l
    obtain ⟨lt, prime⟩ := Nat.mem_primesBelow.mp p
    exact ⟨prime,l,Nat.lt_ceil.mp lt⟩
  have large : (128:ℝ) ≤ Real.exp x₀ := by
    apply (by interval_cert 16 6 : (128:ℝ) < Real.exp 6).le.trans
    exact Real.exp_le_exp.mpr (by linarith)
  have qodd (q : ℕ) (hq : q ∈ Q) : Odd q ∧ (q:ℝ) ≤ T := by
    obtain ⟨hp, l, hi⟩ := qbound q hq
    exact ⟨hp.odd_of_ne_two (by intro eq; subst q; norm_num at l; linarith), hi.le⟩
  have axes (ij : ℕ × ℕ) : I ij ⊆ oddAxis (U ij) ∧ J ij ⊆ oddAxis (V ij) :=
    oddDyadic_axes rs T z Y hY Q qodd ij.1 ij.2
  have yp : 0 < Y := by dsimp [Y]; linarith only [hY]
  have bp : 0 < B := by dsimp [B]; positivity
  have pu (ij : ℕ × ℕ) : 0 < U ij := div_pos (Real.exp_pos _) (by positivity)
  have pv (ij : ℕ × ℕ) : 0 < V ij := div_pos bp (by positivity)
  let rect (ij : ℕ × ℕ) : FourierBox :=
    ⟨I ij,J ij,U ij/2,U ij,V ij/2,V ij,div_pos (pu ij) (by norm_num),div_pos (pv ij) (by norm_num),
      by linarith [pu ij],by linarith [pv ij],
      fun q hq => let loc := oddLocation (pu ij).le ((axes ij).1 hq); ⟨loc.1.le,loc.2⟩,
      fun d hd => let loc := oddLocation (pv ij).le ((axes ij).2 hd); ⟨loc.1.le,loc.2⟩⟩
  let fee (ij : ℕ × ℕ) (k : ℕ) : ℝ := treeFee outer (U ij) (V ij) dens L ((n:ℝ)^2/2) n α k
  have dens0 : 0 ≤ dens := by
    dsimp only [dens, oddPrimeDensity]
    have yp' : 0 < y := by linarith
    have sp : 0 < s := by linarith
    have rat : 0 ≤ Real.log (x₁/x₀) :=
      Real.log_nonneg ((one_le_div (by linarith)).mpr xy)
    exact le_min (by norm_num) (le_min (by positivity) (by positivity))
  have L0 : 0 ≤ L := by
    have : 0 ≤ x₁ := by linarith
    linarith
  have term (ij : ℕ × ℕ) : (fun k : ℕ => fee ij (k+1) * smoothPrice (rect ij) (k+1)
      ((1-(r.delta:ℝ))*n) ((r.delta:ℝ)*n)) =
      treeSmoothTerm outer (U ij) (V ij) dens L α r.delta n := by
    funext k
    simp only [treeSmoothTerm, smoothPrice_eq, fee, rect, Nat.cast_add, Nat.cast_one]
  apply oddTree_smooth_of_boxes r n j lev cut 463181 hn hδ hδ2 ids rect fee
  · intro F vanish
    exact oddDyadic_partition Q T z Y F vanish
  · intro ij hm
    obtain ⟨hleft, hright⟩ := mem_product.mp hm
    obtain ⟨q, hq, eq⟩ := mem_image.mp hleft
    obtain ⟨t, ht, et⟩ := mem_image.mp hright
    have qin : q ∈ I ij := mem_filter.mpr ⟨hq,eq⟩
    have din : t ∈ J ij := mem_filter.mpr ⟨ht,et⟩
    have lower := (qbound _ hq).2.1.trans (oddLocation (pu ij).le ((axes ij).1 qin)).2
    have vl : 128 ≤ V ij := (show (128:ℝ) ≤ t by exact_mod_cast (mem_filter.mp ht).2.1).trans
      (oddLocation (pv ij).le ((axes ij).2 din)).2
    have tier := sl.trans (show x₀-Real.log 2 ≤ Real.log (U ij/2) by
      rw [Real.log_div (pu ij).ne' (by norm_num)]
      linarith [Real.log_exp x₀, Real.log_le_log (Real.exp_pos _) lower])
    have htq : U ij ≤ T := div_le_self (Real.exp_pos _).le (by exact one_le_pow₀ (by norm_num))
    have htd : V ij ≤ B := div_le_self bp.le (by exact one_le_pow₀ (by norm_num))
    have len : 1 + Real.log (if outer then V ij else U ij) ≤ L := by
      split
      · exact (add_le_add_right (Real.log_le_log (pv ij) htd) _).trans lengthD
      · have le := Real.log_le_log (pu ij) htq
        dsimp only [T] at le
        rw [Real.log_exp] at le
        linarith
    have freq := oddBox_frequency_paid fourierAPI h (I ij) (J ij) (U ij) (V ij) x₀ x₁ s y
      ((n:ℝ)^2/2) n L α (fun q => (r.kernel n).W-(r.kernel n).w q) (oddAxisCoeff 463181 z Y)
      outer (large.trans lower) vl (div_pos (pow_pos np 2) (by norm_num))
      (axes ij).1 (axes ij).2 xy hy y0 hs tier
      (fun q hq => qbound _ (mem_filter.mp hq).1) pa
      (fun q hq => aw _ (mem_filter.mp hq).1) (fun d _ => oddMeanCoeff_abs_le ..) len
    cases dir : outer <;>
      simp only [dir,Bool.false_eq_true,ite_false,ite_true] at freq
    · apply majorant_swap
      intro k hk t ht a b ha hb
      simpa only [fee, treeFee, dir, Bool.false_eq_true, ite_false] using freq k hk t ht a b ha hb
    · intro k hk t ht a b ha hb
      simpa only [fee, treeFee, dir, ite_true] using freq k hk t ht a b ha hb
  · intro ij _
    rw [term ij]
    exact treeSmoothTerm_summable outer _ _ dens L α r.delta n (pu ij) (pv ij) dens0 L0 pa.le hδ
      (by linarith) hn
  · apply le_trans _ budget
    apply add_le_add le_rfl
    unfold treeSmoothCharge
    apply le_of_eq
    apply sum_congr rfl
    intro ij _
    rw [term ij]

#print axioms treeSmoothTerm_summable
#print axioms oddTreeGridSmooth
end
end LegendreP2.Proofs.Q6
