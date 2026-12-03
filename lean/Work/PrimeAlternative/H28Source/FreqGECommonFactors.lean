import PrimeAlternative.H28Source.FreqGEPairSum
import LegendreP2.Proofs.H28.FreqGESeries
import PrimeAlternative.H28Source.QuarterCap
import LegendreP2.Proofs.H28.FreqGE58Data
import PrimeAlternative.H28Source.FreqGETruth
import LegendreP2.Proofs.H28.FreqGEPolyData
import PrimeAlternative.H28Source.FreqGEGrid
import PrimeAlternative.H28Source.FreqGETransform

/-! Rational upper data for reciprocal quarter powers, the finite wheel
head and both weighted dyadic series. All scalar tests use arithmetic in ℚ. -/
namespace LegendreP2.Proofs.H28
open Finset
noncomputable section

def geWheelQ (t : ℕ → ℚ) (h : ℕ) :=
  (∑ n ∈ (Icc 1 210).filter (fun n : ℕ => n.Coprime 210), t n) + 48*t 210*(1+4/(h-4:ℚ))

theorem geWheelQ_bound (h : ℕ) (t : ℕ → ℚ) (hz : 4<h)
    (valid : ∀ n ∈ (Icc 1 210).filter (fun n : ℕ => n.Coprime 210), negQuarterTest n h (t n)=true)
    (endpt : negQuarterTest 210 h (t 210)=true) :
    dirichletWheelCap ((h:ℝ)/4) ≤ (geWheelQ t h:ℝ) := by
  have hp : (4:ℝ)<h := by exact_mod_cast hz
  have add : 1+1/((h:ℝ)/4-1) = 1+4/((h:ℝ)-4) := by field_simp
  simp only [dirichletWheelCap,coprimePower,← sum_filter,geWheelQ,Rat.cast_add,
    Rat.cast_sum,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div,Rat.cast_sub,Rat.cast_natCast,Rat.cast_one,add]
  apply add_le_add (sum_le_sum (fun n hn =>
    negQuarterBound n h _ (mem_Icc.mp (mem_filter.mp hn).1).1 (valid n hn)))
  have zz : 0≤1+4/((h:ℝ)-4) := by have := sub_pos.mpr hp; positivity
  simpa only [Nat.cast_ofNat] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (negQuarterBound 210 h _ (by decide) endpt) (by norm_num : (0:ℝ)≤48)) zz

def geSeriesQ (w : ℕ → ℚ) (r : ℚ) :=
  (∑ j ∈ range 12, w j*r^j) + r^12/(1-r)

theorem geSeriesQ_bound (w : ℕ → ℚ) (p : ℕ) (r : ℚ)
    (ok : negQuarterTest 2 p r=true) (r1 : r<1)
    (w0 : ∀ j ∈ range 12, 0 ≤ w j) :
    geAxisSeries (fun j => (w j:ℝ)) 1 (dyadicRatio ((p:ℝ)/4)) 12 ≤ (geSeriesQ w r:ℝ) := by
  let q := dyadicRatio ((p:ℝ)/4)
  have q0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have qr : q ≤ (r:ℝ) := negQuarterBound 2 p r (by decide) ok
  have rlt : (r:ℝ)<1 := by exact_mod_cast r1
  have tail := div_le_div₀ (pow_nonneg (q0.trans qr) 12) (pow_le_pow_left₀ q0 qr 12)
    (by linarith : 0 < 1-(r:ℝ)) (by linarith : 1-(r:ℝ) ≤ 1-q)
  simp only [geAxisSeries,geSeriesQ,one_mul,Rat.cast_add,Rat.cast_sum,Rat.cast_mul,
    Rat.cast_pow,Rat.cast_div,Rat.cast_sub,Rat.cast_one]
  exact add_le_add (sum_le_sum (fun j hj =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q0 qr j) (by exact_mod_cast w0 j hj))) tail

#print axioms negQuarterBound
#print axioms geWheelQ_bound
#print axioms geSeriesQ_bound
end
end LegendreP2.Proofs.H28

/-! Bound the sixteen small-prime shapes by a single rational number
for one monomial. The four powers are quarter-integer numerators. -/
namespace LegendreP2.Proofs.H28
open Finset
noncomputable section

def geFactorQ (a b : ℕ) (ra rb : ℚ) (w : ℕ → ℕ → ℚ) (ta tb : ℕ → ℚ) :=
  (∑ c ∈ gePairClasses, ta c.1 * tb c.2 *
    (geSeriesQ (w (c.1*c.2)) ra * geSeriesQ (w (c.1*c.2)) rb)) *
    ((geWheelQ ta a*(2143/2000))*(geWheelQ tb b*(2143/2000)))

theorem geFactorBound (p q a b : ℕ) (ra rb : ℚ) (w : ℕ → ℕ → ℚ) (ta tb : ℕ → ℚ)
    (pa : 4<a) (pb : 4<b) (rA : negQuarterTest 2 p ra=true ∧ ra<1)
    (rB : negQuarterTest 2 q rb=true ∧ rb<1)
    (tests : ∀ n ∈ (Icc 1 210).filter (fun n : ℕ => n.Coprime 210),
      negQuarterTest n a (ta n)=true ∧ negQuarterTest n b (tb n)=true)
    (last : negQuarterTest 210 a (ta 210)=true ∧ negQuarterTest 210 b (tb 210)=true)
    (heads : ∀ c ∈ gePairClasses, negQuarterTest c.1 a (ta c.1)=true ∧
      negQuarterTest c.2 b (tb c.2)=true ∧ ∀ j ∈ range 12, 0 ≤ w (c.1*c.2) j) :
    gePairFactor ((a:ℝ)/4) ((b:ℝ)/4) (fun d =>
      geAxisSeries (fun j => (w d j:ℝ)) 1 (dyadicRatio ((p:ℝ)/4)) 12 *
      geAxisSeries (fun j => (w d j:ℝ)) 1 (dyadicRatio ((q:ℝ)/4)) 12) ≤
      (geFactorQ a b ra rb w ta tb:ℝ) := by
  have wa := geWheelQ_bound a ta pa (fun n h => (tests n h).1) last.1
  have wb := geWheelQ_bound b tb pb (fun n h => (tests n h).2) last.2
  have a0 : (4:ℝ)<a := by exact_mod_cast pa
  have b0 : (4:ℝ)<b := by exact_mod_cast pb
  have aw : 0 ≤ dirichletWheelCap ((a:ℝ)/4) := by
    simpa using coprimeDirichlet ((a:ℝ)/4) (by linarith only [a0]) 0
  have bw : 0 ≤ dirichletWheelCap ((b:ℝ)/4) := by
    simpa using coprimeDirichlet ((b:ℝ)/4) (by linarith only [b0]) 0
  have shapePos (d : ℕ) (u : ℝ) (u0 : 0 ≤ u) (u1 : u<1) (h : ∀ j ∈ range 12, 0 ≤ w d j) :
      0 ≤ geAxisSeries (fun j => (w d j:ℝ)) 1 u 12 := by
    apply add_nonneg
    · exact sum_nonneg (fun j hj => mul_nonneg (show (0:ℝ)≤(w d j:ℝ) by exact_mod_cast h j hj) (pow_nonneg u0 _))
    · positivity
  have ratio (n : ℕ) (x : ℚ) (r : negQuarterTest 2 n x=true ∧ x<1) :
      0 ≤ dyadicRatio ((n:ℝ)/4) ∧ dyadicRatio ((n:ℝ)/4) < 1 := by
    exact ⟨Real.rpow_nonneg (by norm_num) _,(negQuarterBound 2 n x (by decide) r.1).trans_lt (by exact_mod_cast r.2)⟩
  have rp := ratio p ra rA
  have rq := ratio q rb rB
  unfold gePairFactor geFactorQ
  push_cast
  apply mul_le_mul
  · apply sum_le_sum
    intro c hc
    obtain ⟨A,B,nonneg⟩ := heads c hc
    have ind := mem_product.mp (mem_filter.mp hc).1
    have cp := Nat.pos_of_mem_divisors ind.1
    have cq := Nat.pos_of_mem_divisors ind.2
    have sa := geSeriesQ_bound (w (c.1*c.2)) p ra rA.1 rA.2 nonneg
    have sb := geSeriesQ_bound (w (c.1*c.2)) q rb rB.1 rB.2 nonneg
    have posa := shapePos _ _ rp.1 rp.2 nonneg
    have posb := shapePos _ _ rq.1 rq.2 nonneg
    have xa := negQuarterBound c.1 a _ cp A
    have xb := negQuarterBound c.2 b _ cq B
    have posxa := (Real.rpow_nonneg (Nat.cast_nonneg c.1) _).trans xa
    have posxb := (Real.rpow_nonneg (Nat.cast_nonneg c.2) _).trans xb
    exact mul_le_mul (mul_le_mul xa xb (Real.rpow_nonneg (Nat.cast_nonneg _) _) posxa)
      (mul_le_mul sa sb posb (posa.trans sa)) (mul_nonneg posa posb) (mul_nonneg posxa posxb)
  · have left := mul_le_mul_of_nonneg_right wa (by norm_num : (0:ℝ) ≤ 2143/2000)
    have right := mul_le_mul_of_nonneg_right wb (by norm_num : (0:ℝ) ≤ 2143/2000)
    rw [show (1.0715:ℝ)=2143/2000 by norm_num]
    exact mul_le_mul left right (mul_nonneg bw (by norm_num)) (mul_nonneg (aw.trans wa) (by norm_num))
  · positivity
  · apply sum_nonneg
    intro c hc
    obtain ⟨A,B,nonneg⟩ := heads c hc
    have za : (0:ℝ) ≤ ta c.1 := by exact_mod_cast (of_decide_eq_true A).1
    have zb : (0:ℝ) ≤ tb c.2 := by exact_mod_cast (of_decide_eq_true B).1
    have sa := (shapePos _ _ rp.1 rp.2 nonneg).trans (geSeriesQ_bound _ _ _ rA.1 rA.2 nonneg)
    have sb := (shapePos _ _ rq.1 rq.2 nonneg).trans (geSeriesQ_bound _ _ _ rB.1 rB.2 nonneg)
    exact mul_nonneg (mul_nonneg za zb) (mul_nonneg sa sb)

#print axioms geFactorBound
end
end LegendreP2.Proofs.H28

/-! Remove the block-specific Gram parameter before replaying the finite
wheel sum. The two short dyadic series scale with the reciprocal Gram,
whereas both geometric tails stay fixed. -/
namespace LegendreP2.Proofs.H28
open Finset

def geHeadQ (w : ℕ → ℚ) (r : ℚ) := ∑ j ∈ range 12, w j*r^j
def geTailQ (r : ℚ) := r^12/(1-r)

def geWheelPolynomial (a b : ℕ) (ra rb : ℚ) (w : ℕ → ℕ → ℚ)
    (ta tb : ℕ → ℚ) (k : Fin 3) : ℚ :=
  (∑ c ∈ gePairClasses, let d := c.1*c.2
    let h := geHeadQ (w d) ra
    let h' := geHeadQ (w d) rb
    let t := geTailQ ra
    let t' := geTailQ rb
    ta c.1*tb c.2*(![t*t',h*t'+t*h',h*h'] k))*
    ((geWheelQ ta a*(2143/2000))*(geWheelQ tb b*(2143/2000)))

theorem geFactorPolynomial (a b : ℕ) (ra rb z : ℚ) (w : ℕ → ℕ → ℚ)
    (ta tb : ℕ → ℚ) :
    geFactorQ a b ra rb (fun d j => z*w d j) ta tb =
      let P := geWheelPolynomial a b ra rb w ta tb
      P 0+P 1*z+P 2*z^2 := by
  have ax (d : ℕ) (r : ℚ) : geSeriesQ (fun j => z*w d j) r = z*geHeadQ (w d) r+geTailQ r := by
    simp only [geSeriesQ,geHeadQ,geTailQ,mul_assoc,← mul_sum]
  let K := (geWheelQ ta a*(2143/2000))*(geWheelQ tb b*(2143/2000))
  let part := fun (c : ℕ × ℕ) (k : Fin 3) => ta c.1*tb c.2*
    (![geTailQ ra*geTailQ rb,
      geHeadQ (w (c.1*c.2)) ra*geTailQ rb+geTailQ ra*geHeadQ (w (c.1*c.2)) rb,
      geHeadQ (w (c.1*c.2)) ra*geHeadQ (w (c.1*c.2)) rb] k)
  have rect (c : ℕ × ℕ) :
      ta c.1*tb c.2*(geSeriesQ (fun j => z*w (c.1*c.2) j) ra*geSeriesQ (fun j => z*w (c.1*c.2) j) rb) =
        part c 0+part c 1*z+part c 2*z^2 := by
    simp only [ax,part,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    change _ = _+_*z+ta c.1*tb c.2*(_*_)*z^2
    ring
  change (∑ c ∈ gePairClasses, _)*K = (∑ c ∈ gePairClasses, part c 0)*K+
    (∑ c ∈ gePairClasses, part c 1)*K*z+(∑ c ∈ gePairClasses, part c 2)*K*z^2
  simp only [rect,sum_add_distrib,← sum_mul]
  ring

#print axioms geFactorPolynomial
end LegendreP2.Proofs.H28

/-! The four quarter powers and all entries of the fixed 210-class wheel
table are checked once before forming the shared quadratic coefficients. -/
namespace LegendreP2.Proofs.H28
open Finset
noncomputable section

def ge58P : Fin 4 → ℕ := ![4,2,6,1]
def ge58Q : Fin 4 → ℕ := ![2,4,6,3]
def ge58A : Fin 4 → ℕ := ![6,6,10,5]
def ge58B : Fin 4 → ℕ := ![6,6,8,6]

def ge58Test (i : Fin 4) : Prop :=
  let p := ge58P i
  let q := ge58Q i
  let a := ge58A i
  let b := ge58B i
  let ra := ge58Ratio p
  let rb := ge58Ratio q
  let ta := ge58NegPower a
  let tb := ge58NegPower b
  4<a ∧ 4<b ∧ (negQuarterTest 2 p ra=true ∧ ra<1) ∧
  (negQuarterTest 2 q rb=true ∧ rb<1) ∧
  (∀ n ∈ (Icc 1 210).filter (fun n : ℕ => n.Coprime 210),
      negQuarterTest n a (ta n)=true ∧ negQuarterTest n b (tb n)=true) ∧
  (negQuarterTest 210 a (ta 210)=true ∧ negQuarterTest 210 b (tb 210)=true) ∧
  ∀ c ∈ gePairClasses, negQuarterTest c.1 a (ta c.1)=true ∧
      negQuarterTest c.2 b (tb c.2)=true ∧ ∀ j ∈ range 12, 0 ≤ ge58Amplitude (c.1*c.2) j

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ge58Checked (i : Fin 4) : ge58Test i := by
  unfold ge58Test
  fin_cases i <;> decide +kernel

#print axioms ge58Checked
end
end LegendreP2.Proofs.H28

/-! The same four quadratic bounds and dyadic amplitude table apply to
every positive rational Gram lower bound. -/
namespace LegendreP2.Proofs.H28
open Finset
noncomputable section

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem geUniversalCoefficients (i : Fin 4) (k : Fin 3) :
    geWheelPolynomial (ge58A i) (ge58B i) (ge58Ratio (ge58P i)) (ge58Ratio (ge58Q i))
      ge58Amplitude (ge58NegPower (ge58A i)) (ge58NegPower (ge58B i)) k ≤ gePolynomialBound i k := by
  fin_cases i <;> fin_cases k <;> decide +kernel

theorem geSpatialBound (G : ℚ) (pos : 0<G) (i : Fin 4) :
    gePairFactor ((geA4 i:ℝ)/4) ((geB4 i:ℝ)/4) (geShape (geDataWeight G) i) ≤ (geSpatialQ G i:ℝ) := by
  let z : ℚ := 55/G
  have zp : 0≤z := div_nonneg (by norm_num) pos.le
  let w := fun d j => z*ge58Amplitude d j
  have ax (d : ℕ) (p : ℕ) :
      geAxisSeries (geDataWeight G d) 1 (dyadicRatio ((p:ℝ)/4)) 12 =
        geAxisSeries (fun j => (w d j:ℝ)) 1 (dyadicRatio ((p:ℝ)/4)) 12 := by
    unfold geAxisSeries
    congr 1
  obtain ⟨ha,hb,rA,rB,test,last,head⟩ := ge58Checked i
  have bound := geFactorBound (ge58P i) (ge58Q i) (ge58A i) (ge58B i) _ _ w
    (ge58NegPower (ge58A i)) (ge58NegPower (ge58B i)) ha hb rA rB test last
    (fun c hc => ⟨(head c hc).1,(head c hc).2.1,fun j hj => mul_nonneg zp ((head c hc).2.2 j hj)⟩)
  have shape : geShape (geDataWeight G) i=(fun d =>
    geAxisSeries (fun j => (w d j:ℝ)) 1 (dyadicRatio ((ge58P i:ℝ)/4)) 12 *
    geAxisSeries (fun j => (w d j:ℝ)) 1 (dyadicRatio ((ge58Q i:ℝ)/4)) 12) := by
    funext d
    simp only [geShape,ax,geP4,geQ4,ge58P,ge58Q]
  rw [shape]
  apply bound.trans
  apply Rat.cast_le.mpr
  unfold w
  rw [geFactorPolynomial]
  exact add_le_add (add_le_add (geUniversalCoefficients i 0)
    (mul_le_mul_of_nonneg_right (geUniversalCoefficients i 1) zp))
    (mul_le_mul_of_nonneg_right (geUniversalCoefficients i 2) (sq_nonneg z))

#print axioms geSpatialBound
end
end LegendreP2.Proofs.H28
