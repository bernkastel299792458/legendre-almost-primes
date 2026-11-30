import LegendreP2.Skeleton.Core

/-! The Fourier inputs of S5/LEDGER_S5.md, S7/FOURIER_PROOF.md and
S8/CERT_S8.md §§1–2. All frequencies are in cycles. In a separated box the
constant factor in the physical modulus (2, ge², etc.) is absorbed into the
three length parameters X, l, s. The common additive shift is retained. -/
namespace LegendreP2.Skeleton
noncomputable section
open scoped BigOperators

def saw (t : ℝ) : ℝ := Int.fract t - 1/2
def fourierE (t : ℝ) : ℂ := Complex.exp ((2*Real.pi*t : ℝ) * Complex.I)
def vaalerW (z : ℝ) : ℝ := z + Real.pi*z*(1-z)*Real.cot (Real.pi*z)
def vaalerPoly (K : ℕ) (t : ℝ) : ℝ :=
  -∑ k ∈ Finset.Icc 1 K, vaalerW (k/(K+1 : ℝ)) *
    Real.sin (2*Real.pi*k*t) / (Real.pi*k)
def fejerPoly (K : ℕ) (t : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.Icc 1 K, (1-k/(K+1 : ℝ)) * Real.cos (2*Real.pi*k*t)
def VaalerBound : Prop := (∀ z ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ vaalerW z ∧ vaalerW z ≤ 1) ∧
  ∀ K : ℕ, 1 ≤ K → ∀ t : ℝ, |saw t - vaalerPoly K t| ≤ fejerPoly K t / (2*(K+1 : ℝ))

/-- B1 · R4/VAALER_PROOF.md interpolation and signs, F5/BRIEF.md.
Independent. Includes integer jumps. 1800–4200 lines, very high. -/
theorem vaalerBound : VaalerBound := by sorry

def freqBand (a b : ℝ) : Finset ℤ := Finset.Icc (⌊a-1/2⌋+1) (⌈b+1/2⌉-1)
def oddIntegral (G a b : ℝ) (k : ℤ) : ℂ :=
  ∫ t in a..b, fourierE (-G/(2*t+1) - k*t)
def oddPoisson : Prop := ∀ U G : ℝ, 2 ≤ U → 0 < G →
  let a := (U/2-1)/2
  let b := (U-1)/2
  let α := 2*G/U^2
  let β := 8*G/U^2
  ‖(∑ j ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, fourierE (-G/(2*(j : ℝ)+1))) -
    ∑ k ∈ freqBand α β, oddIntegral G a b k‖ ≤ 4 + 3/Real.pi * Real.log (β-α+2)

/-- B2 · S2/PRIME.md P1 (P), V5/BILINEAR_AUDIT.md, right-closed odd box.
Independent. Only the reciprocal phase specialization is required.
1800–4200 lines, very high. -/
theorem oddPoisson_bound : oddPoisson := by sorry

def oddStationary : Prop := ∀ U G : ℝ, 2 ≤ U → 0 < G →
  let a := (U/2-1)/2
  let b := (U-1)/2
  ‖oddIntegral G a b 0‖ ≤ U^2/(2*Real.pi*G) ∧
    ∀ k : ℤ, ‖oddIntegral G a b k‖ ≤ 4 / Real.sqrt (Real.pi*(8*G/U^3))

/-- B3a · S2/PRIME.md P1, first derivative and second derivative after
splitting at |f'|=s. Independent. 600–1500 lines, high. -/
theorem oddStationary_bound : oddStationary := by sorry

def fullAxis (U R : ℝ) : Finset ℕ := Finset.Ioc ⌊U⌋₊ ⌊R⌋₊
def spacingPrice (U R G : ℝ) : ℝ :=
  let spacing := 2*G/R^3
  5/2 + min (1/(Real.pi*(G/R^2))) (2/Real.sqrt (Real.pi*spacing)) +
    5*(G/U^2)/Real.sqrt spacing
def Spacing : Prop := ∀ U R G : ℝ, 0 < U → 2*U ≤ R → 0 < G →
  ‖∑ j ∈ fullAxis U R, fourierE (-G/j)‖ ≤ spacingPrice U R G

/-- B3b · S2/TYPE_II.md §1 Lemma 1, including empty intervals and the
large-spacing alternative. Independent. 700–1700 lines, high. -/
theorem spacing_bound : Spacing := by sorry

def singleSum (I J : Finset ℕ) (a b : ℕ → ℂ) (y : ℝ) : ℂ :=
  ∑ u ∈ I, ∑ v ∈ J, a u * b v * fourierE (y/((u : ℝ)*v))
def oddAxis (U : ℝ) : Finset ℕ := (fullAxis (U/2) U).filter Odd

/-- Cauchy before taking absolute values in the second moment. This version
accepts lcm coefficients of either size and keeps the shifted pair masses. -/
def weightedSingle : Prop := ∀ (U R Y : ℝ) (I J : Finset ℕ) (a b : ℕ → ℂ),
  0 < U → 2*U ≤ R → 0 < Y → I ⊆ fullAxis U R → (∀ v ∈ J, 0 < v) →
  ‖singleSum I J a b Y‖^2 ≤ (∑ u ∈ I, ‖a u‖^2) *
    ∑ v ∈ J, ∑ w ∈ J, ‖b v‖ * ‖b w‖ *
      (if v = w then ((fullAxis U R).card : ℝ)
       else spacingPrice U R (Y*|(v : ℝ)⁻¹-(w : ℝ)⁻¹|))

/-- B4a · S2/TYPE_II.md §1 Lemma 2 and V5/BILINEAR_AUDIT.md lcm branch.
Depends on B3b. 500–1200 lines, high. -/
theorem weightedSingle_bound (h : Spacing) : weightedSingle := by sorry

def oddSingle : Prop := ∀ (U V Y a b η L : ℝ) (I J : Finset ℕ) (A B : ℕ → ℂ),
  2 ≤ U → 2 ≤ V → 0 < Y → 0 ≤ a → 0 ≤ b → 0 ≤ η →
  I ⊆ oddAxis U → J ⊆ oddAxis V → (I.card : ℝ) ≤ a*U → (J.card : ℝ) ≤ b*V →
  ((oddAxis U).card : ℝ) ≤ η*U → 1+Real.log V ≤ L →
  (∀ u ∈ I, ‖A u‖ ≤ 1) → (∀ v ∈ J, ‖B v‖ ≤ 1) →
  let P := 4 + 3/Real.pi * Real.log (2 + 12*Y/(U^2*V))
  ‖singleSum I J A B Y‖ ≤ Real.sqrt (a*η*b)*U*Real.sqrt V +
    b*Real.sqrt (a*P)*Real.sqrt U*V +
    Real.sqrt (a*b*L/(2*Real.pi))*(U*V)^(3/2 : ℝ)/Real.sqrt Y +
    4*(2/Real.pi)^(1/4 : ℝ)*Real.sqrt a*b*U^(1/4 : ℝ)*V^(3/4 : ℝ)*Y^(1/4 : ℝ)

/-- B4b · S2/PRIME.md P1, V5/BILINEAR_AUDIT.md, odd-axis four terms.
Depends on B2,B3a. Counts a,b supplied by I5/I6 or finite support.
800–2000 lines, very high. -/
theorem oddSingle_bound (hp : oddPoisson) (hs : oddStationary) : oddSingle := by sorry

def sawSum (I J : Finset ℕ) (a b : ℕ → ℂ) (X θ : ℝ) : ℂ :=
  ∑ u ∈ I, ∑ v ∈ J, a u*b v*(saw (X/((u : ℝ)*v)+θ) : ℝ)

/-- Uniform in both separated weights, including their absolute values, and
in the phase between the endpoints. The axes may be exchanged by the caller. -/
def FrequencyMajorant (I J : Finset ℕ) (A B : ℕ → ℝ) (X H : ℝ) (price : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ y ∈ Set.Icc X (X+H), ∀ a b : ℕ → ℂ,
    (∀ u ∈ I, ‖a u‖ ≤ A u) → (∀ v ∈ J, ‖b v‖ ≤ B v) →
    ‖singleSum I J a b (k*y)‖ ≤ price k

structure FourierBox where
  left : Finset ℕ
  right : Finset ℕ
  u₀ : ℝ
  u₁ : ℝ
  v₀ : ℝ
  v₁ : ℝ
  hu : 0 < u₀
  hv : 0 < v₀
  u_order : u₀ ≤ u₁
  v_order : v₀ ≤ v₁
  u_mem : ∀ u ∈ left, (u : ℝ) ∈ Set.Icc u₀ u₁
  v_mem : ∀ v ∈ right, (v : ℝ) ∈ Set.Icc v₀ v₁

def hardPrice (K : ℕ) (k : ℕ) (l m : ℝ) : ℝ :=
  let J := (K+1 : ℝ)
  vaalerW (k/J)/(Real.pi*k)*min 1 (Real.pi*k*l/m) + (1-k/J)/J

def HardBound : Prop := ∀ (r : FourierBox) (a b : ℕ → ℂ) (X l θ : ℝ) (K : ℕ)
    (price : ℕ → ℝ), 0 ≤ l → 1 ≤ K →
    FrequencyMajorant r.left r.right (fun u => ‖a u‖) (fun v => ‖b v‖) X l price →
    ‖sawSum r.left r.right a b X θ - sawSum r.left r.right a b (X+l) θ‖ ≤
    (∑ u ∈ r.left, ‖a u‖)*(∑ v ∈ r.right, ‖b v‖)/(K+1 : ℝ) +
      2 * ∑ k ∈ Finset.Icc 1 K, price k * hardPrice K k l (r.u₀*r.v₀)

/-- Enumerate original triples by naturals. Signed and absolute-weight
Fourier transforms may now be regrouped in different ways. In particular
Möbius separation never inflates the DC mass in this bound. -/
def OriginalHard : Prop := ∀ (I : Finset ℕ) (w t₀ t₁ : ℕ → ℝ) (K : ℕ), 1 ≤ K →
  let J := (K+1 : ℝ)
  let tr := fun (v t : ℕ → ℝ) (k : ℕ) => ∑ i ∈ I, (v i : ℂ)*fourierE (k*t i)
  let aw := fun i => |w i|
  |∑ i ∈ I, w i*(saw (t₀ i)-saw (t₁ i))| ≤ (∑ i ∈ I, aw i)/J +
    ∑ k ∈ Finset.Icc 1 K,
      (vaalerW (k/J)/(Real.pi*k)*‖tr w t₀ k - tr w t₁ k‖ +
       (1-k/J)/J * (‖tr aw t₀ k‖ + ‖tr aw t₁ k‖))

/-- B5a · V5/BILINEAR_AUDIT.md, Fejér constant frequency before expanding
the square; S7/FOURIER_PROOF.md §1. Depends on B1. 130–350 lines, high. -/
theorem originalHard_bound (h : VaalerBound) : OriginalHard := by sorry

/-- B5 · S2/LEMMA_B_PLUS.md (D),(H), S7/FOURIER_PROOF.md §1. Depends on B1;
instantiate the uniform majorant from B4. Fejér DC charges original absolute mass.
700–1700 lines, very high. -/
theorem hardFourier_bound (h : VaalerBound) : HardBound := by sorry

def smoothPrice (r : FourierBox) (k : ℕ) (l s : ℝ) : ℝ :=
  min 1 (min (Real.pi*k*l/(r.u₀*r.v₀)) (r.u₁*r.v₁/(Real.pi*k*s))) / (Real.pi*k)
def SmoothBound : Prop := ∀ (r : FourierBox) (a b : ℕ → ℂ) (X l s θ : ℝ)
    (price : ℕ → ℝ), 0 < s → 0 ≤ l →
    FrequencyMajorant r.left r.right (fun u => ‖a u‖) (fun v => ‖b v‖) X (l+s) price →
    let term := fun i : ℕ => price (i+1) * smoothPrice r (i+1) l s
    Summable term →
    ‖(∫ t in (0 : ℝ)..s, sawSum r.left r.right a b (X+t) θ -
      sawSum r.left r.right a b (X+l+t) θ)‖ / s ≤ 2 * ∑' i, term i

/-- B6 · S8/CERT_S8.md §1, V7/window_notes.md. Fejér limit/integration,
factor the lower and upper axis ratios separately. Depends on a uniform
single-frequency price (B4). 900–2300 lines, very high. -/
theorem smoothFourier_bound : SmoothBound := by sorry

structure FourierAPI : Prop where
  weighted : weightedSingle
  odd : oddSingle
  hard : HardBound
  original : OriginalHard
  smooth : SmoothBound

theorem fourierAPI : FourierAPI :=
  ⟨weightedSingle_bound spacing_bound, oddSingle_bound oddPoisson_bound oddStationary_bound,
    hardFourier_bound vaalerBound, originalHard_bound vaalerBound, smoothFourier_bound⟩

end
end LegendreP2.Skeleton
