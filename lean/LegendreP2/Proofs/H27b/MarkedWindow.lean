import LegendreP2.Proofs.H27b.MarkedChecker
import LegendreP2.Proofs.H27b.RootWindow

/-! S5 MAIN_S5 §2. Move the true marked prefix subtraction to the prime
axis, and sum signed lower bounds for the exact, half-open fine intervals. -/
noncomputable section
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27 Finset

theorem markedPrefix_sub (r : BandRow) (n : ℕ) (u v : ℚ)
    (hlo : (r.kernel n).z ≤ r.cut n u) (huv : r.cut n u ≤ r.cut n v) :
    markedPrefix r n v - markedPrefix r n u =
      markedAxis n r.delta (r.cut n u) (r.cut n v) (r.kernel n).w (fun _ => (r.kernel n).Z) := by
  classical
  let F := fun p => (r.kernel n).w p * quotientSift n r.delta p (r.kernel n).Z
  have eqn (a : ℚ) : markedPrefix r n a =
      markedAxis n r.delta (r.kernel n).z (r.cut n a) (r.kernel n).w (fun _ => (r.kernel n).Z) :=
    (markedAxis_eq ..).symm
  have hu : axisPrimes (r.kernel n).z (r.cut n v) =
      axisPrimes (r.kernel n).z (r.cut n u) ∪ axisPrimes (r.cut n u) (r.cut n v) := by
    ext p
    simp only [Finset.mem_union,axis_mem]
    grind
  have hd : Disjoint (axisPrimes (r.kernel n).z (r.cut n u))
      (axisPrimes (r.cut n u) (r.cut n v)) :=
    disjoint_left.mpr fun p hp hq => (axis_mem.mp hp).2.2.not_ge (axis_mem.mp hq).2.1
  rw [eqn,eqn]
  change (∑ p ∈ axisPrimes _ _, F p) - (∑ p ∈ axisPrimes _ _, F p) = ∑ p ∈ axisPrimes _ _, F p
  rw [hu,sum_union hd]
  ring

theorem s5Cut_mono (i : S5Index) (n : ℕ) (hc : (s5Row i).Contains (logX n)) :
    Monotone ((s5Row i).cut n) := by
  intro a b hab
  apply Real.rpow_le_rpow_of_exponent_le _ (Rat.cast_le.mpr hab)
  change 1 ≤ Real.exp (((s5Row i).tau:ℝ)*logX n)
  apply Real.one_le_exp_iff.mpr
  exact mul_nonneg (Rat.cast_nonneg.mpr (s5Frozen i).tau.le)
    ((Rat.cast_nonneg.mpr (s5Frozen i).lo.le).trans hc.1)

def markedNet (s : MarkedFine) := markedMoney s.mainNum - markedMoney s.absNum

def FineMarkedSupport (i : S5Index) (s : MarkedFine) := OnRow (s5Row i) fun n =>
  ∀ p ∈ axisPrimes ((s5Row i).cut n s.lo) ((s5Row i).cut n s.hi),
    ((s5Row i).unitMass n * (markedNet s:ℝ)) * (p:ℝ)⁻¹ ≤
      ((s5Row i).kernel n).w p * quotientSift n 0 p ((s5Row i).kernel n).Z

def markedCover (start stop : ℚ) : List MarkedFine → Bool
  | [] => decide (start = stop)
  | s :: ss => decide (start = s.lo ∧ s.lo ≤ s.hi) && markedCover s.hi stop ss

private theorem support_sum (i : S5Index) (n : ℕ) (hn : 1 ≤ n)
    (hc : (s5Row i).Contains (logX n)) {a b : ℚ} (ss : List MarkedFine)
    (ha : (s5Row i).a ≤ a) (hf : markedCover a b ss = true)
    (hp : ∀ s ∈ ss, FineMarkedSupport i s) :
    (ss.map fun s => (s5Row i).unitMass n * (markedNet s:ℝ) *
      (markedPrefixH (s5Row i) n s.hi - markedPrefixH (s5Row i) n s.lo)).sum ≤
      markedPrefix (s5Row i) n b - markedPrefix (s5Row i) n a := by
  let r := s5Row i
  induction ss generalizing a with
  | nil =>
    have h : a = b := of_decide_eq_true hf
    simp [h]
  | cons s ss ih =>
    obtain ⟨⟨rfl,hle⟩,ht⟩ : (a = s.lo ∧ s.lo ≤ s.hi) ∧ markedCover s.hi b ss = true := by
      simpa [markedCover] using hf
    have tail := ih (ha.trans hle) ht (fun t h => hp _ (List.mem_cons_of_mem _ h))
    have hL := s5Cut_mono i n hc ha
    have hU := s5Cut_mono i n hc hle
    have part := sum_le_sum (hp s (by simp) n hn hc)
    rw [← mul_sum,axis_mass hU] at part
    have eqn := markedPrefix_sub r n s.lo s.hi hL hU
    have hδ : (r.delta:ℝ) = 0 := by rw [(s5Frozen i).hard]; norm_num
    unfold markedAxis at eqn
    rw [hδ] at eqn
    change _ ≤ ∑ p ∈ axisPrimes (r.cut n s.lo) (r.cut n s.hi),
      (r.kernel n).w p * quotientSift n 0 p (r.kernel n).Z at part
    rw [← eqn] at part
    simp only [List.map_cons,List.sum_cons,markedPrefixH] at tail ⊢
    linarith only [tail,part]

theorem markedAbsolute_fromFine (i : S5Index) (book : S5Cell → MarkedBlock) (c : S5Cell)
    (ha : (s5Row i).a ≤ c.lo) (hab : c.method.isAbsolute = true)
    (hf : markedCover c.lo c.hi (book c).steps = true)
    (hp : ∀ s ∈ (book c).steps, FineMarkedSupport i s) :
    S5MarkedCell i (markedModel i book) c := by
  intro n hn hc
  let r := s5Row i
  have eqn (ss : List MarkedFine) :
      -(r.unitMass n * (ss.map fun s => (-(markedMoney s.mainNum:ℝ)) *
        (markedPrefixH r n s.hi - markedPrefixH r n s.lo)).sum) -
      r.unitMass n * (ss.map fun s => (markedMoney s.absNum:ℝ) *
        (markedPrefixH r n s.hi - markedPrefixH r n s.lo)).sum =
      (ss.map fun s => r.unitMass n * (markedNet s:ℝ) *
        (markedPrefixH r n s.hi - markedPrefixH r n s.lo)).sum := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      simp only [List.map_cons,List.sum_cons, markedNet,Rat.cast_sub] at ih ⊢
      linarith only [ih]
  rw [← sub_le_iff_le_add]
  simp only [markedModel,markedSteps,hab,ite_true, Bool.false_eq_true,ite_false, List.map_map,
    Function.comp_def,markedTerm,Rat.cast_neg]
  exact (eqn _).le.trans (support_sum i n hn hc _ ha hf hp)

end LegendreP2.Proofs.H27b
