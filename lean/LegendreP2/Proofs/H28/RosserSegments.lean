import LegendreP2.Proofs.H28.RosserFront
import LegendreP2.Proofs.H28.RosserNumbers

/-! S7 §4. A nonincreasing integer step function stores each front profile.
Suffixes are stored only at the left edge of each constant interval. -/
namespace LegendreP2.Proofs.H28
open G11 Finset
noncomputable section
namespace RosserTable

private theorem locate (j : ℕ) (hj : j < W) :
    idx j < count ∧ edge (idx j) ≤ j ∧ j < edge (idx j+1) := by
  unfold idx edge
  simp only [count, W] at *
  split_ifs <;> omega

private theorem locate_succ (j : ℕ) (hj : j < W) :
    idx (j+1) = idx j ∨ (idx (j+1) = idx j+1 ∧ edge (idx (j+1)) = j+1) := by
  unfold idx edge
  simp only [count, W] at *
  split_ifs <;> omega

private theorem align (j : ℕ) (h : j < W) :
    (2*g ≤ j → 2*g ≤ edge (idx j)) ∧
    (3*g ≤ j → 3*g ≤ edge (idx j)) ∧ (g ≤ j → g ≤ edge (idx j)) := by
  unfold idx edge
  simp only [count,W,g] at *
  split_ifs <;> omega

def profile (v : Data) : Profiles := fun p j => (val v p j : ℚ)/scale

theorem check_sound (v t : Data) (ck : ∀ i, i < count → SegmentOK v t i)
    (endT : ∀ p, t p count = 0 ∧ t p (count+1) = 0) :
    FrontCheck g W (100027/100000) (profile v) := by
  have vdec (p : Bool) : Antitone (val v p) := by
    apply antitone_nat_of_succ_le
    intro j
    by_cases h : j < W
    · obtain hij | ⟨hij,_⟩ := locate_succ _ h
      · simp only [val, hij, le_refl]
      · simpa only [val, hij] using ((ck _ (locate j h).1).1 p).1
    · have beyond : 270336 ≤ j := Nat.le_of_not_gt h
      simp [val, idx, show ¬j < 36864 by omega,
        show ¬j < 61440 by omega, show ¬j < 102400 by omega,
        show ¬j+1 < 36864 by omega, show ¬j+1 < 61440 by omega,
        show ¬j+1 < 102400 by omega, show ¬j+1 < W by omega, h]
  have tsucc (p : Bool) (j : ℕ) (h : j < W) :
      val v p j + tail v t p (j+1) = tail v t p j := by
    obtain ⟨hl,_,hr⟩ := locate j h
    obtain he | ⟨he,hj⟩ := locate_succ j h
    · unfold tail val
      rw [he, show edge (idx j+1)-j = (edge (idx j+1)-(j+1))+1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    · have atEdge : tail v t p (j+1) = t p (idx (j+1)) := by
        by_cases hi : j+1 < W
        · have eq := ((ck _ (locate (j+1) hi).1).1 p).2
          unfold tail val
          simpa only [hj] using eq
        · have eq : j+1 = W := by omega
          rw [eq]
          change t p (count+1) + 0 * _ = t p count
          simp [(endT p).1, (endT p).2]
      have edgeNext : edge (idx j+1) = j+1 := by simpa only [he] using hj
      rw [atEdge, he, tail, edgeNext]
      simp [Nat.add_comm]
  have tdec (p : Bool) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ W) :
      tail v t p b ≤ tail v t p a := by
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b hab ih =>
      have hs := tsucc p b (by omega)
      exact (by omega : tail v t p (b+1) ≤ tail v t p b).trans (ih (by omega))
  have total (p : Bool) (a n : ℕ) (h : a+n ≤ W) :
      ∑ i ∈ range n, val v p (a+i) ≤ tail v t p a := by
    suffices (∑ i ∈ range n, val v p (a+i)) + tail v t p (a+n) = tail v t p a by omega
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, Nat.add_assoc, show a+(n+1) = (a+n)+1 by omega, tsucc p (a+n) (by omega)]
      exact ih (by omega)
  have direct (p : Bool) (j : ℕ) (hj : j < W) (hg : g ≤ edge (idx j))
      (ok : DirectOK v t p (idx j)) :
      frontDirect g W (100027/100000) j (profile v (!p)) ≤ profile v p j := by
    let a := edge (idx j)
    have ha : a ≤ j := (locate j hj).2.1
    have apos : 0 < a := lt_of_lt_of_le (by decide : 0 < g) hg
    have an : (0:ℚ) < a := by exact_mod_cast apos
    have aj : (a:ℚ) ≤ j := by exact_mod_cast ha
    have m := total (!p) (j-g) (W-(j-g)) (by omega)
    have n := m.trans (tdec (!p) (Nat.sub_le_sub_right ha g) (by omega))
    have atom := vdec (!p) (Nat.sub_le_sub_right ha g)
    have raw : (27:ℚ)*a*val v (!p) (a-g) + 100027*tail v t (!p) (a-g)
          ≤ 100000*a*val v p j := by exact_mod_cast ok
    have s : (∑ i ∈ range (W-(j-g)), (val v (!p) (j-g+i) : ℚ)) ≤
        tail v t (!p) (a-g) := by exact_mod_cast n
    have va : (val v (!p) (j-g) : ℚ) ≤ val v (!p) (a-g) := by exact_mod_cast atom
    unfold profile frontDirect
    rw [← sum_div]
    have coeff := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 100027/100000) an aj
    calc
      _ ≤ (100027/100000-1) * ((val v (!p) (a-g):ℚ)/scale) +
          (100027/100000/(a:ℚ)) * ((tail v t (!p) (a-g):ℚ)/scale) := by
        apply add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right va (by norm_num)) (by norm_num))
        apply mul_le_mul coeff (div_le_div_of_nonneg_right s (by norm_num)) <;> positivity
      _ ≤ _ := by
        field_simp
        linarith only [raw]
  have sh (j : ℕ) (hl : g ≤ j) (hh : j < 3*g) :
      3*(100027/100000)/gridPoint g j * (1 + profile v true (3*g)) ≤ 1 + profile v true j := by
    have hw : j < W := hh.trans_le (by decide)
    let a := edge (idx j)
    have ha : a ≤ j := (locate j hw).2.1
    have low := (align j hw).2.2 hl
    have raw := (ck _ (locate j hw).1).2.2.2 low (lt_of_le_of_lt ha hh)
    have num := raw.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 100000 ha))
    have num' : 3*100027*(g:ℚ)*((scale:ℚ)+val v true (3*g)) ≤
      100000*(j:ℚ)*((scale:ℚ)+val v true j) := by exact_mod_cast num
    have pos : (0:ℚ) < j := by exact_mod_cast (by omega : 0 < j)
    unfold gridPoint profile
    field_simp
    linarith only [num']
  have d3 := direct true (3*g) (by decide) (by decide)
    ((ck (idx (3*g)) (by decide)).2.2.1 (by decide))
  have short (j : ℕ) (hl : g ≤ j) (hh : j < 3*g) :
      3*(100027/100000)/gridPoint g j - 1 ≤ profile v true j -
        frontStep g W (100027/100000) (profile v) true j := by
    have hw : j < W := hh.trans_le (by decide)
    simp only [frontStep, Bool.true_eq, if_true, and_self, hl, hw, hh, Bool.not_true]
    have e := sh j hl hh
    have mul := mul_le_mul_of_nonneg_left d3 (by unfold gridPoint; positivity :
      0 ≤ 3*(100027/100000:ℚ)/gridPoint g j)
    simp only [Bool.not_true] at mul
    linarith only [e,mul]
  refine ⟨fun p j => by unfold profile; positivity, ?_, short⟩
  intro p j
  by_cases dom : (if p then g else 2*g) ≤ j ∧ j < W
  · cases p with
    | false =>
      change 2*g ≤ j ∧ j < W at dom
      have h := (align j dom.2).1 dom.1
      simpa [frontStep, dom.1, dom.2] using direct false j dom.2 (by omega)
        ((ck _ (locate j dom.2).1).2.1 h)
    | true =>
      change g ≤ j ∧ j < W at dom
      by_cases hh : j < 3*g
      · have main := short j dom.1 hh
        have pos : (0:ℚ) < j := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < g) dom.1)
        have low : 1 ≤ 3*(100027/100000:ℚ)/gridPoint g j := by
          unfold gridPoint
          have : (j:ℚ) < 3*g := by exact_mod_cast hh
          field_simp
          linarith
        linarith only [main,low]
      · have h := (align j dom.2).2.1 (le_of_not_gt hh)
        simpa [frontStep, dom.1,dom.2, hh] using direct true j dom.2 (by omega)
          ((ck _ (locate j dom.2).1).2.2.1 h)
  · simpa [frontStep, dom, profile] using (show (0:ℚ) ≤ (val v p j:ℚ)/scale by positivity)

end RosserTable
end
end LegendreP2.Proofs.H28
