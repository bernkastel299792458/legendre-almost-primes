import LegendreP2.Proofs.H27b.TailTerms
import LegendreP2.Proofs.G27.ShellGeometric

/-! S5 ASSEMBLY section 4. Real-valued costs used both in the actual window proof
and in the six-term rational tariff checker. -/
noncomputable section
namespace LegendreP2.Proofs.H27b.Tail
open LegendreP2.Proofs.G27

def flat (κ L : ℝ) := (51/100)/(314/100)+1/2+(κ/(314/100))*L

def space (tag t₀ t₁ σ d p phase L : ℝ) : ℝ :=
  tag^d / (1-(2:ℝ)^(-d)) / (1-(2:ℝ)^(-p)) *
  (1-(2:ℝ)^(-p)*Real.exp (-(p*(t₁-t₀))*L)) *
  Real.exp (-(1/2-p*t₁-d*σ-phase)*L)

def productTerm (cap V d p phase L : ℝ) :=
  shellGeometric cap d * V^p * Real.exp (phase*L)

def weights (ρ L κ : ℝ) : ShellTerms where
  dc := (33/128)*ρ
  diagonal := 2*Real.sqrt ((33/128)*(33/128)*ρ)*flat κ L
  poisson := 2*ρ*Real.sqrt (33/128)*flat κ L*Real.sqrt (9+(1+κ)*L)
  zero := 2*Real.sqrt ((33/128)*ρ)*flat κ L*Real.sqrt L
  stationary := 16*Real.sqrt (33/128)*ρ*flat κ L

def ShellTotal (A : ShellTerms) (G : ℝ → ℝ → ℝ → ℝ) (κ : ℝ) : ℝ :=
  A.dc*G 1 1 (-κ) + A.diagonal*G 1 (1/2) 0 + A.poisson*G (1/2) 1 0 +
    A.zero*G (3/2) (3/2) (-1/2) + A.stationary*G (1/4) (3/4) ((1+κ)/4)

def normalizedShells (t₀ t₁ σ κ ρ L : ℝ) : ℝ :=
  256*ρ*Real.exp ((t₁-1/2)*L) +
    ShellTotal (weights ρ L κ) (fun d p s => space (10331/100000) t₀ t₁ σ d p s L) κ

end LegendreP2.Proofs.H27b.Tail
