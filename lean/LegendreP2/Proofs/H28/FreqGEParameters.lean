import LegendreP2.Proofs.H28.FreqCharge
import LegendreP2.Interval.Tactic

/-! Four spatial powers and their endpoint envelope. The interval width
and the inverse-square-root coefficient are supplied by the row. -/
namespace LegendreP2.Proofs.H28
noncomputable section

def geP4 : Fin 4 → ℕ := ![4,2,6,1]
def geQ4 : Fin 4 → ℕ := ![2,4,6,3]
def gePhase : Fin 4 → ℝ := ![0,0,-1/2,1/4]
def geA4 : Fin 4 → ℕ := ![6,6,10,5]
def geB4 : Fin 4 → ℕ := ![6,6,8,6]

structure GESpacingLog where
  logCap : ℝ
  inverse : ℝ
  log0 : 0 ≤ logCap
  inv0 : 0 ≤ inverse
  bound : 2*logCap ≤ 3*inverse^2

def geLog339 : GESpacingLog := ⟨340,16,by norm_num,by norm_num,by norm_num⟩
def geLog468 : GESpacingLog := ⟨469,20,by norm_num,by norm_num,by norm_num⟩
def geCoeff (i : Fin 4) (L : GESpacingLog := geLog339) : ℝ := ![72/100,2,L.inverse,4] i

def geEndpointBill (B : Fin 4 → ℝ) (X H : ℝ) : FrequencyEnvelope :=
  ⟨B 0+B 1,B 2/Real.sqrt X,B 3*(X+H)^(1/4:ℝ)⟩

end
end LegendreP2.Proofs.H28
