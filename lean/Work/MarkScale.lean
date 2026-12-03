import RestrictedDiscount
import LegendreP2.Proofs.H28.PriceOddMesh
namespace K1Next.Wide.MovingMarks
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 LegendreP2.Interval Finset Real
noncomputable section
set_option maxHeartbeats 0

structure Tile where
  hi : ℚ
  logRatio : ℚ
  rad : ℚ
  gain : ℚ
  witness : GramWitness

def edge (r : BandRow) (tiles : ℕ→Tile) : ℕ→ℚ
  | 0 => r.a
  | i+1 => (tiles i).hi
def Tile.peak (t : Tile) (r : BandRow) : ℚ :=
  min (r.curve*9*(r.U-1/3)*t.hi^2) (t.hi-r.V)
def Tile.gram (t : Tile) : ℚ := t.rad+t.gain
def Tile.rate (t : Tile) (r : BandRow) : ℚ :=
  t.peak r*(1/t.gram+(1397/2000)/(t.gram^2*(r.tau*r.lo)))
def Tile.check (t : Tile) (r : BandRow) (j : BlockJob) (a : ℚ) : Prop :=
  let L := r.tau*r.lo
  0<a ∧ a≤t.hi ∧ 11≤a*L ∧ 11≤t.hi*L ∧ 0≤t.peak r ∧
  t.hi/a ≤ (expPoint 12 t.logRatio).lo ∧ 0<t.gram ∧
  restrictedSlabOK t.rad j.block.lo L L t.gain t.witness ∧
  K1Next.raySlope t.rad j.block.lo L t.gain t.witness≤0 ∧
  38≤t.rad*L ∧ t.rad≥0 ∧ (2*t.rad+t.hi+j.block.hi)*r.tau=1/2
instance (t : Tile) (r : BandRow) (j : BlockJob) (a : ℚ) : Decidable (t.check r j a) := by
  unfold Tile.check;infer_instance

def meshFee (r : BandRow) (k : ℕ) (ts : ℕ→Tile) : ℚ :=
  joinedFee k (fun i=>(ts i).rate r) (fun i=>1/(edge r ts i*(r.tau*r.lo))^3) (fun i=>(ts i).logRatio)
def frame (r : BandRow) (j : BlockJob) (lev cut fee : ℚ) (k : ℕ) (ts : ℕ→Tile) : Prop :=
  r.delta=0 ∧ 0<r.tau*r.lo ∧ 0≤r.U-r.V ∧ r.V≤r.a ∧
    0≤r.curve*9*(r.U-1/3) ∧ 0<r.a ∧ min cut (lev/3)≤(ts k).hi ∧ meshFee r k ts≤fee
instance (r : BandRow) (j : BlockJob) (lev cut fee : ℚ) (k : ℕ) (ts : ℕ→Tile) : Decidable (frame r j lev cut fee k ts) := by
  unfold frame;infer_instance

theorem scaledTariff (H M R A g ell L : ℝ) (height : 0<H) (pos : 0<g) (L0 : 0<L)
    (Lle : L≤ell) (peak : 0≤A) (coupling : M*R^2 ≤ H/2) :
    ell*(A*(1/(g*ell)+M*((1397/1000)*R^2/(g*ell)^2)/H))
      ≤ A*(1/g+(1397/2000)/(g^2*L)) := by
  have ep := L0.trans_le Lle
  have den : 0 < g^2*ell := by positivity
  have cut := (div_le_iff₀ height).mpr (show M*R^2≤(1/2)*H by linarith only [coupling])
  have bound := mul_le_mul_of_nonneg_left cut (show 0≤(1397/1000)/(g^2*ell) by positivity)
  have shrink : (1397/2000)/(g^2*ell) ≤ (1397/2000)/(g^2*L) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left Lle (sq_nonneg _))
  have scaled : ell*(1/(g*ell)+M*((1397/1000)*R^2/(g*ell)^2)/H) ≤ 1/g+(1397/2000)/(g^2*L) := by
    calc _ = 1/g+((1397/1000)/(g^2*ell))*((M*R^2)/H) := by field_simp <;> ring
         _ ≤ 1/g+((1397/1000)/(g^2*ell))*(1/2) := add_le_add_right bound _
         _ = 1/g+(1397/2000)/(g^2*ell) := by ring
         _ ≤ _ := add_le_add_right shrink _
  calc _ = A*(ell*(1/(g*ell)+M*((1397/1000)*R^2/(g*ell)^2)/H)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left scaled peak

theorem coupling (r : BandRow) (n q : ℕ) (hn : 0<n) (hq : 0<q) (t : Tile) (j : BlockJob)
    (eq : (2*t.rad+t.hi+j.block.hi)*r.tau=1/2) (ell : ℝ) (shape : ell=(r.tau:ℝ)*logX n)
    (qbound : (q:ℝ)≤exp ((j.block.hi:ℝ)*ell)) :
    exp ((t.hi:ℝ)*ell) * exp ((t.rad:ℝ)*ell)^2 ≤ (2*(n:ℝ)/q)/2 := by
  have qp : 0<(q:ℝ) := by exact_mod_cast hq
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have Q := mul_le_mul_of_nonneg_left qbound (show 0≤exp ((t.hi:ℝ)*ell)*exp ((t.rad:ℝ)*ell)^2 by positivity)
  have equal : (exp ((t.hi:ℝ)*ell)*exp ((t.rad:ℝ)*ell)^2)*exp ((j.block.hi:ℝ)*ell) = n := by
    rw [sq,←exp_add,←exp_add,←exp_add,←exp_log np]
    congr 1
    have e := (Rat.cast_inj (α:=ℝ)).mpr eq
    push_cast at e
    rw [shape,logX,Real.log_pow]
    push_cast
    linear_combination 2*Real.log n*e
  have bound := Q.trans equal.le
  simpa only [show (2*(n:ℝ)/q)/2=(n:ℝ)/q by ring] using (le_div_iff₀ qp).mpr bound
#print axioms scaledTariff
#print axioms coupling
end
end K1Next.Wide.MovingMarks

