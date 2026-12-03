import MarkMesh
namespace K1Next.Wide.SquareMarks
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 Finset Real LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 0
structure Primary where
  rad : ℚ
  cut : ℚ
  gain : ℚ
structure Bin extends MovingMarks.Tile where
  alpha : ℚ
def edge (r : BandRow) (ts : ℕ→Bin) : ℕ→ℚ
  | 0 => r.a
  | i+1 => (ts i).hi
def floorCoeff (P : Primary) (t : Bin) (a : ℚ) : ℚ := t.alpha*a/(P.rad+P.gain)
def bandPeak (P : Primary) (j : BlockJob) (r : BandRow) (t : Bin) (a : ℚ) : ℚ :=
  max 0 (t.toTile.peak r-(r.U-j.block.hi)*(floorCoeff P t a)^2)
def rate (P : Primary) (j : BlockJob) (r : BandRow) (t : Bin) (a : ℚ) : ℚ :=
  bandPeak P j r t a*(1/t.toTile.gram+(1397/2000)/(t.toTile.gram^2*(r.tau*r.lo)))
def Bin.check (P : Primary) (t : Bin) (r : BandRow) (j : BlockJob) (a : ℚ) : Prop :=
  let L := r.tau*r.lo
  let c := min t.rad j.block.lo
  0<a ∧ a≤t.hi ∧ 28≤a*L ∧ 28≤t.hi*L ∧ 0≤t.toTile.peak r ∧
  t.hi/a ≤ (expPoint 12 t.logRatio).lo ∧ 0<t.toTile.gram ∧
  restrictedSlabOK t.rad c L L t.gain t.witness ∧
  K1Next.raySlope t.rad c L t.gain t.witness≤0 ∧
  38≤t.rad*L ∧ 0≤t.rad ∧ (2*t.rad+t.hi+j.block.hi)*r.tau=1/2 ∧
  0≤t.alpha ∧ t.alpha≤1 ∧ 1.481≤((1-t.alpha)*a+P.gain-0.00001*P.rad)*L
instance (P : Primary) (t : Bin) (r : BandRow) (j : BlockJob) (a : ℚ) : Decidable (t.check P r j a) := by unfold Bin.check; infer_instance
def meshFee (P : Primary) (r : BandRow) (j : BlockJob) (k : ℕ) (ts : ℕ→Bin) : ℚ :=
  joinedFee k (fun i=>rate P j r (ts i) (edge r ts i)) (fun i=>1/(edge r ts i*(r.tau*r.lo))^3) (fun i=>(ts i).logRatio)
def frame (P : Primary) (r : BandRow) (j : BlockJob) (fee : ℚ) (k : ℕ) (ts : ℕ→Bin) : Prop :=
  r.delta=0 ∧ 0<r.tau*r.lo ∧ 0≤r.U-r.V ∧ r.V≤r.a ∧ 0≤r.curve*9*(r.U-1/3) ∧
  0<r.a ∧ P.cut≤(ts k).hi ∧ meshFee P r j k ts≤fee ∧ 0<P.rad ∧ 0<P.rad+P.gain ∧ j.block.hi≤r.U
instance (P : Primary) (r : BandRow) (j : BlockJob) (fee : ℚ) (k : ℕ) (ts : ℕ→Bin) : Decidable (frame P r j fee k ts) := by unfold frame;infer_instance

def MarkRate (r : BandRow) (j : BlockJob) (P : Primary) (fee : ℚ) : Prop :=
  OnRow r fun n=>∀ q∈LegendreInputs.primesLT (r.cut n j.block.hi), r.cut n j.block.lo≤(q:ℝ) →
    quotientTotal r n q (remainingMarks (r.kernel n) q (gramSupport (r.cut n P.rad) (r.cut n P.cut))) ≤ r.unitMass n*fee/q

theorem cap {r : BandRow} {j : BlockJob} {P : Primary} {t : Bin} {a : ℚ} {k : LegendreP2.Skeleton.Greaves}
    {q p : ℕ} {rad cut ell low : ℝ} (prime : p.Prime) (one : 1<rad) (inside : (p:ℝ)<rad)
    (large : 28≤log p) (below : (a:ℝ)*ell≤log p) (el : low≤ell) (ep : 0<low)
    (shape : log rad=(P.rad:ℝ)*ell) (gp : 0<(P.rad:ℝ)+P.gain) (den : ((P.rad:ℝ)+P.gain)*ell ≤ gram (gramSupport rad cut))
    (a0 : 0≤(a:ℝ)) (alpha0 : 0≤(t.alpha:ℝ)) (alpha1 : (t.alpha:ℝ)≤1)
    (test : 1.481≤((1-(t.alpha:ℝ))*a+P.gain-0.00001*P.rad)*low)
    (pay : k.w p≤(t.toTile.peak r:ℝ)) (amp0 : 0≤(r.U:ℝ)-j.block.hi)
    (amp : (r.U:ℝ)-j.block.hi≤k.W-k.w q) :
    pairWeight k q (gramSupport rad cut) p ≤ (bandPeak P j r t a:ℝ) := by
  have pos := ep.trans_le el
  have z := restrictedDiscount prime one inside large below el ep shape gp den alpha0 alpha1 test
  have anchor := mul_le_mul_of_nonneg_left ((le_div_iff₀ pos).mpr below) alpha0
  have lc : (floorCoeff P t a:ℝ) ≤ 1+selbergCoeff (gramSupport rad cut) p := by
    rw [floorCoeff,Rat.cast_div,Rat.cast_mul,Rat.cast_add,div_le_iff₀ gp]
    exact (anchor.trans z).trans_eq (mul_comm _ _)
  have c0 : 0≤(floorCoeff P t a:ℝ) := by rw [floorCoeff,Rat.cast_div,Rat.cast_mul,Rat.cast_add];positivity
  have square := pow_le_pow_left₀ c0 lc 2
  have paid := mul_le_mul amp square (sq_nonneg _) (amp0.trans amp)
  unfold pairWeight bandPeak
  push_cast
  exact max_le_max le_rfl (sub_le_sub pay paid)
#print axioms cap
end
end K1Next.Wide.SquareMarks


