import PrimeAlternative.RayTerms

namespace PrimeAlternative.K1Ray
open Real Finset LegendreP2.Skeleton LegendreP2.Proofs H28 G28 K1Next.Wide DC950_0
noncomputable section

def mainPower (v : Entry) : ℚ := r.tau*(B v).hi+(3/2)*(r.tau*v.rad)
def termCap (v : Entry) (i : Fin 4) : ℚ := if i=0 then mainPower v else 23/50
def exactExponentTest (v : Entry) : Bool := decide (∀ i : Fin 4,
  let p := (geP4 i:ℚ)/4
  let q := (geQ4 i:ℚ)/4
  r.tau*(B v).hi*p+r.tau*v.rad*(p+q)+spectralSlope v i ≤ termCap v i)
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem exactExponents : rows.all (fun v => if v.layout=.ge then exactExponentTest v else true)=true := by decide +kernel

theorem exactPhasePrice (v : Entry) (hv : v∈rows) (ly : v.layout=.ge) {L W : ℝ} (hL : 0 ≤ L)
    (low : exp L ≤ W) (high : W ≤ 6*exp ((1+(v.kappa:ℝ))*L)) (i : Fin 4) :
    let T := exp (((r.tau:ℝ)*(B v).hi)*L)
    let R := exp (((r.tau:ℝ)*v.rad)*L)
    T^((geP4 i:ℝ)/4)*R^(((geP4 i:ℝ)/4)+((geQ4 i:ℝ)/4))*W^(gePhase i) ≤
      2*exp ((termCap v i:ℝ)*L) := by
  let p := (geP4 i:ℝ)/4
  let q := (geQ4 i:ℝ)/4
  have checked : exactExponentTest v=true := by simpa [ly] using List.all_eq_true.mp exactExponents v hv
  have num := (Rat.cast_le (K:=ℝ)).mpr (of_decide_eq_true (show decide _=true from checked) i)
  push_cast at num
  have cost : W^(gePhase i) ≤ 2*exp ((spectralSlope v i:ℝ)*L) := by
    have wp := (exp_pos _).trans_le low
    have neg := Real.rpow_le_rpow_of_nonpos (exp_pos L) low (by norm_num : -(1/2:ℝ) ≤ 0)
    rw [← Real.exp_mul,mul_comm L] at neg
    have grow := Real.rpow_le_rpow wp.le high (by norm_num : (0:ℝ) ≤ 1/4)
    rw [Real.mul_rpow (by norm_num) (exp_pos _).le,←Real.exp_mul] at grow
    have six : (6:ℝ)^(1/4:ℝ) ≤ 2 := (show (6:ℝ)^(1/4:ℝ) < 2 by interval_cert 28 16).le
    fin_cases i
    · norm_num [gePhase,spectralSlope]
    · norm_num [gePhase,spectralSlope]
    · change W^(-1/2:ℝ) ≤ 2*exp (((-1/2:ℚ):ℝ)*L)
      push_cast
      simp only [neg_div] at *
      nlinarith only [neg,exp_pos ((-(1/2):ℝ)*L)]
    · change W^(1/4:ℝ) ≤ 2*exp ((((1+v.kappa)/4:ℚ):ℝ)*L)
      push_cast
      convert grow.trans (mul_le_mul_of_nonneg_right six (exp_pos _).le) using 2 <;> ring_nf
  dsimp only

  rw [←Real.exp_mul,←Real.exp_mul,←exp_add]
  calc
    _ ≤ exp _ * (2*exp ((spectralSlope v i:ℝ)*L)) := mul_le_mul_of_nonneg_left cost (exp_pos _).le
    _ = 2*exp ((((r.tau:ℝ)*(B v).hi)*((geP4 i:ℝ)/4)+((r.tau:ℝ)*v.rad)*
        (((geP4 i:ℝ)/4)+((geQ4 i:ℝ)/4))+(spectralSlope v i:ℝ))*L) := by
      rw [show ∀ a b : ℝ, exp a * (2*exp b) = 2*exp (a+b) from fun a b => by rw [exp_add]; ring]
      congr 2;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right num hL)) (by norm_num)

#print axioms exactPhasePrice
end
end PrimeAlternative.K1Ray

