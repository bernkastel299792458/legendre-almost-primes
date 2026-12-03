import LegendreP2.Proofs.G28.PresievedSquare
import LegendreP2.Proofs.G28.WheelDiscrepancy
import LegendreP2.Interval.Tactic

/-! U2t, S7 §§I–II. A finite presieved square gives an affine bound in
the length of every hard quotient window. All support and coefficient
hypotheses below are finite predicates over integers and rationals. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 Finset

def wheelGram (S : Finset ℕ) (w : ℕ → ℚ) : ℚ :=
  ∑ d ∈ S, ∑ e ∈ S, w d * w e / ↑(Nat.lcm d e)

def wheelNorm (S : Finset ℕ) (w : ℕ → ℚ) : ℚ := ∑ d ∈ S, |w d|

/-- Rates per unit length and per interval, including their wheel factors. -/
def WheelRates (M phi : ℕ) (a b : ℤ) (S : Finset ℕ) (w : ℕ → ℚ)
    (maximum : ℕ) (main err : ℚ) : Prop :=
  0 < M ∧ 1 ∈ S ∧ w 1 = 1 ∧
  (∀ d ∈ S, 0 < d ∧ d ≤ maximum ∧ d.Coprime M) ∧
  (∀ p ∈ M.primeFactors, p ≤ maximum) ∧
  phi / (M : ℚ) * wheelGram S w ≤ main ∧
  ((b : ℚ) - a + phi) / M * (wheelNorm S w)^2 ≤ err

instance (M phi : ℕ) (a b : ℤ) (S : Finset ℕ) (w : ℕ → ℚ)
    (maximum : ℕ) (main err : ℚ) : Decidable (WheelRates M phi a b S w maximum main err) := by
  unfold WheelRates
  infer_instance

theorem wheelSquare_charge (r : BandRow) (n q M phi : ℕ) (a b : ℤ) (S : Finset ℕ)
    (w : ℕ → ℚ) (B : ℕ) (main err : ℚ) (hD : 1 < (r.kernel n).D)
    (hard : r.delta = 0) (hq : 0 < q) (hzq : (r.kernel n).z ≤ q)
    (hz : (B : ℝ) < (r.kernel n).z) (period : WheelPrefixBounds M phi a b)
    (rates : WheelRates M phi a b S w B main err) :
    outerCharge r n q ≤ ((r.kernel n).W - (r.kernel n).w q) *
      ((main : ℝ) * (2*(n:ℝ)/q) + err) := by
  classical
  obtain ⟨hM, one, norm, support, primes, hmain, herr⟩ := rates
  let P := ∏ d ∈ S, d
  let w' (d : ℕ) : ℝ := w d
  have small (p : ℕ) (hp : p.Prime) (dvd : p ∣ M * P) : (p : ℝ) < (r.kernel n).z := by
    apply lt_of_le_of_lt _ hz
    apply Nat.cast_le.mpr
    rcases hp.dvd_mul.mp dvd with hm | hP
    · exact primes _ (hp.mem_primeFactors hm hM.ne')
    · obtain ⟨d, hd, hpd⟩ := (hp.prime.dvd_finsetProd_iff (fun d : ℕ => d)).mp hP
      exact (Nat.le_of_dvd (support d hd).1 hpd).trans (support d hd).2.1
  have poss (d e : ℕ) (hd : d ∈ S) (he : e ∈ S) : 0 < d.lcm e :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero (support d hd).1.ne' (support e he).1.ne')
  have lcms (d : ℕ) (hd : d ∈ S) (e : ℕ) (he : e ∈ S) :
      0 < d.lcm e ∧ (d.lcm e).Coprime M :=
    ⟨poss d e hd he, (Nat.coprime_mul_iff_left.mpr ⟨(support d hd).2.2,
      (support e he).2.2⟩).of_dvd_left (Nat.lcm_dvd (dvd_mul_right d e) (dvd_mul_left e d))⟩
  let v := (phi : ℝ) / M
  let delta := ((b : ℝ) - a + phi) / M
  have disc (d : ℕ) (hd : d ∈ S) (e : ℕ) (he : e ∈ S) := wheel_discrepancy_of_prefix
    M phi a b hM period (n^2) (n^2+2*n) (q * d.lcm e) (by omega) (Nat.mul_pos hq (poss d e hd he))
  have bound := outerCharge_le_presieved_square r n q M P hD hard hq hzq small S w' one
    (by simp [w', norm]) (fun _ hd => Finset.dvd_prod_of_mem (fun d : ℕ => d) hd) v delta lcms
    (by
      intro d hd e he
      have h := disc d hd e he
      push_cast at h
      dsimp only [v, delta]
      convert h using 2 <;> ring)
  refine bound.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (min_le_left _ _)))
  have hm := (Rat.cast_le (K:=ℝ)).mpr hmain
  have hδ := (Rat.cast_le (K:=ℝ)).mpr herr
  unfold wheelGram at hm
  unfold wheelNorm at hδ
  push_cast at hm hδ
  have mainBound : v * gramForm S w' w' ≤ main := hm
  have errorBound : delta * (∑ d ∈ S, |w' d|)^2 ≤ err := hδ
  have hnq : 0 ≤ 2*(n : ℝ)/q := by positivity
  rw [mul_right_comm v _ (gramForm S w' w')]
  exact add_le_add (mul_le_mul_of_nonneg_right mainBound hnq) errorBound

#print axioms wheelSquare_charge
end LegendreP2.Proofs.H28
