import LegendreP2.Proofs.H27b.MarkedWindow
import LegendreP2.Proofs.G27.OddLattice
import LegendreP2.Proofs.G16.F2a

/-! S5 MAIN_S5 §§2,5. A common lower tree on the coarse block controls
the primes with adverse lattice sign. The frozen fine heights are summed over
their actual prime intervals and the oscillation is charged once. -/
noncomputable section
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27 Finset

theorem bandShell_neg (f : FourierAPI) (side : TreeSide) (z : ℝ) (tags : ℕ → ℝ)
    (Y cap V : ℝ) (P : Finset ℕ) (n K : ℕ) (hn : 0 < n) (hK : 1 ≤ K)
    (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ (p:ℝ) ≤ V) (hc : ModulusCap side tags z Y cap) :
    -(∑ p ∈ P, treeLatticeError side n 0 p z tags Y) ≤ bandShellPrice P cap V n K := by
  classical
  let E (p : ℕ) := treeLatticeError side n 0 p z tags Y
  have partition : (∑ j ∈ P.image (denShell V), ∑ p ∈ denSlice P V j, E p) = ∑ p ∈ P, E p :=
    sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem (denShell V)) _
  change -(∑ p ∈ P, E p) ≤ _
  rw [← partition,← sum_neg_distrib]
  apply sum_le_sum
  intro j hj
  have loc p (h : p ∈ denSlice P V j) : 2 ≤ denTop V j ∧ p ∈ oddAxis (denTop V j) := by
    obtain ⟨hm, he⟩ := mem_filter.mp h
    obtain ⟨hpr, hg, hv⟩ := hp p hm
    have hl := denShell_spec hpr.pos hv
    change denTop V (denShell V p)/2 < (p:ℝ) ∧ (p:ℝ) ≤ denTop V (denShell V p) at hl
    rw [he] at hl
    have h2 : (2:ℝ) ≤ denTop V j := (show (2:ℝ) ≤ p by exact_mod_cast hpr.two_le).trans hl.2
    exact ⟨h2, mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith)).mpr hl.1,
        Nat.le_floor hl.2⟩, hpr.odd_of_ne_two (by omega)⟩⟩
  obtain ⟨p, hp', he⟩ := mem_image.mp hj
  exact (neg_le_abs _).trans (treeShell_abs_bound f side z tags Y cap (denTop V j) _ n K hn hK
    (loc p (mem_filter.mpr ⟨hp', he⟩)).1 (fun q hq => (loc q hq).2) hc)

private theorem axis_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    (∑ p ∈ axisPrimes a b, f p) + (∑ p ∈ axisPrimes b c, f p) =
      ∑ p ∈ axisPrimes a c, f p := by
  classical
  have eqn : axisPrimes a b ∪ axisPrimes b c = axisPrimes a c := by
    ext p
    simp only [mem_union,axis_mem]
    grind
  have hd : Disjoint (axisPrimes a b) (axisPrimes b c) :=
    disjoint_left.mpr fun p hp hq => (axis_mem.mp hp).2.2.not_ge (axis_mem.mp hq).2.1
  rw [← sum_union hd,eqn]

private theorem cover_le {a b : ℚ} {cs : List MarkedFine}
    (h : markedCover a b cs = true) : a ≤ b := by
  induction cs generalizing a with
  | nil => exact (of_decide_eq_true h : a = b).le
  | cons s ss ih =>
    simp only [markedCover,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1 ▸ h.1.2.trans (ih h.2)

private theorem sum_fine (i : S5Index) (n : ℕ) (hc : (s5Row i).Contains (logX n))
    (F : ℕ → ℝ) {a b : ℚ} (ss : List MarkedFine) (fit : markedCover a b ss = true)
    (hp : ∀ s ∈ ss, ∀ p ∈ axisPrimes ((s5Row i).cut n s.lo) ((s5Row i).cut n s.hi),
      ((s5Row i).unitMass n * (markedMoney s.mainNum:ℝ)) * (p:ℝ)⁻¹ ≤ F p) :
    (ss.map fun s => (s5Row i).unitMass n * (markedMoney s.mainNum:ℝ) *
      (markedPrefixH (s5Row i) n s.hi - markedPrefixH (s5Row i) n s.lo)).sum ≤
      ∑ p ∈ axisPrimes ((s5Row i).cut n a) ((s5Row i).cut n b), F p := by
  induction ss generalizing a with
  | nil =>
    have heq : a = b := of_decide_eq_true fit
    have emp : axisPrimes ((s5Row i).cut n a) ((s5Row i).cut n b) = ∅ := by
      ext p
      simp only [axis_mem,heq,Finset.notMem_empty,iff_false]
      grind
    simp [emp]
  | cons s ss ih =>
    obtain ⟨⟨rfl,hle⟩,ht⟩ : (a = s.lo ∧ s.lo ≤ s.hi) ∧ markedCover s.hi b ss = true := by
      simpa [markedCover] using fit
    have H := sum_le_sum (hp s (by simp))
    have mono := s5Cut_mono i n hc
    rw [← mul_sum,axis_mass (mono hle)] at H
    exact (add_le_add H (ih ht (fun t h => hp _ (List.mem_cons_of_mem _ h)))).trans_eq
      (axis_add (mono hle) (mono (cover_le ht)) F)

def MarkedShellJob (i : S5Index) (c : S5Cell) (d amp fee : ℚ) (freq : ℕ → ℕ) :=
  OnRow (s5Row i) fun n => ∀ P ⊆ axisPrimes ((s5Row i).cut n c.lo) ((s5Row i).cut n c.hi),
    (amp:ℝ)*bandShellPrice P (0.10331*Real.exp ((d:ℝ)*logX n)) ((s5Row i).cut n c.hi)
      n (freq n) ≤ (s5Row i).unitMass n*(fee:ℝ)

theorem markedFourier_fromWitness (rs : RosserAPI)
    (f : FourierAPI) (i : S5Index) (book : S5Cell → MarkedBlock) (c : S5Cell)
    (d amp : ℚ) (freq : ℕ → ℕ) (hf : c.method.isAbsolute = false)
    (ha : (s5Row i).a ≤ c.lo) (hA : 0 ≤ amp) (hK : ∀ n, 1 ≤ freq n)
    (fit : markedCover c.lo c.hi (book c).steps = true)
    (hgeo : OnRow (s5Row i) fun n => 2 < (s5Row i).cut n c.lo ∧ 2 < ((s5Row i).kernel n).Z)
    (wit : OnRow (s5Row i) fun n =>
      let r := s5Row i
      let Y := Real.exp ((d:ℝ)*logX n)
      ∃ t : ℕ → ℝ, ModulusCap .lower t (r.kernel n).Z Y (0.10331*Y) ∧
      ∀ s ∈ (book c).steps, ∀ p ∈ axisPrimes (r.cut n s.lo) (r.cut n s.hi),
        ∃ w : ℝ, 0 ≤ w ∧ w ≤ (r.kernel n).w p ∧ w ≤ (amp:ℝ) ∧
          r.unitMass n*(markedMoney s.mainNum:ℝ) ≤
            w*((n:ℝ)*densityMain .lower (oddPrimes (r.kernel n).Z) t Y))
    (shell : MarkedShellJob i c d amp (markedMoney (book c).fee) freq) :
    S5MarkedCell i (markedModel i book) c := by
  classical
  intro n hn hc
  let r := s5Row i
  let z := (r.kernel n).Z
  let Y := Real.exp ((d:ℝ)*logX n)
  let V := r.cut n c.hi
  let P := axisPrimes (r.cut n c.lo) V
  obtain ⟨t,hcap,hdens⟩ := wit n hn hc
  let err (p : ℕ) := treeLatticeError .lower n 0 p z t Y
  let B := P.filter (fun p => err p < 0)
  let F (p : ℕ) := (r.kernel n).w p * quotientSift n 0 p z +
    (amp:ℝ)*(if err p < 0 then -err p else 0)
  obtain ⟨h2,hZ⟩ := hgeo n hn hc
  have hδ : (r.delta:ℝ) = 0 := by rw [(s5Frozen i).hard]; norm_num
  have each (s : MarkedFine) (hs : s ∈ (book c).steps) (p : ℕ)
      (hp : p ∈ axisPrimes (r.cut n s.lo) (r.cut n s.hi)) :
      (r.unitMass n*(markedMoney s.mainNum:ℝ))*(p:ℝ)⁻¹ ≤ F p := by
    obtain ⟨w,hw,hwP,hwA,hmain⟩ := hdens s hs p hp
    have hpr := (axis_mem.mp hp).1
    have tree := (quotientTree_bounds rs n 0 p z t Y hZ).1
    rw [quotientTree_expansion LegendreP2.Proofs.G16.residue_mass _ _ _ _ _ _ _ hn hpr.pos (by norm_num)] at tree
    norm_num only [sub_zero,one_mul,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at tree
    have nonneg : 0 ≤ quotientSift n 0 p z := by
      unfold quotientSift weightedTotal
      apply sum_nonneg
      intro m _
      simp only [windowWeight,ite_true]
      unfold siftIndicator
      split_ifs <;> norm_num
    have main := mul_le_mul_of_nonneg_right hmain (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) p))
    have branch := mul_le_mul_of_nonneg_left tree hw
    have hwQ := mul_le_mul_of_nonneg_right hwP nonneg
    change _ ≤ (r.kernel n).w p * quotientSift n 0 p z +
      (amp:ℝ)*(if err p < 0 then -err p else 0)
    change w*((n/p:ℝ)*densityMain .lower (oddPrimes z) t Y + err p) ≤ _ at branch
    change _ ≤ w*((n:ℝ)*densityMain .lower (oddPrimes z) t Y)*(p:ℝ)⁻¹ at main
    rw [div_eq_mul_inv] at branch
    split_ifs with he
    · nlinarith only [main,branch,hwQ,mul_le_mul_of_nonneg_right hwA (neg_nonneg.mpr he.le)]
    · nlinarith only [main,branch,hwQ,mul_nonneg hw (le_of_not_gt he)]
  have ss := sum_fine i n hc F _ fit each
  have sub : B ⊆ P := filter_subset _ _
  have hneg := bandShell_neg f .lower z t Y _ V B n (freq n) hn (hK _) (fun p hp => by
    obtain ⟨pr,lo,hi⟩ := axis_mem.mp (sub hp)
    exact ⟨pr,by exact_mod_cast h2.trans_le lo, hi.le⟩) hcap
  have budget := (mul_le_mul_of_nonneg_left hneg (Rat.cast_nonneg.mpr hA)).trans
    (shell n hn hc B sub)
  have sumErr : (∑ p ∈ P, if err p < 0 then -err p else 0) = -(∑ p ∈ B, err p) := by
    rw [← sum_neg_distrib]
    exact (sum_filter ..).symm
  have zz := markedPrefix_sub r n c.lo c.hi (s5Cut_mono i n hc ha)
    (s5Cut_mono i n hc (cover_le fit))
  unfold markedAxis at zz
  rw [hδ] at zz
  change _ = ∑ p ∈ P, (r.kernel n).w p * quotientSift n 0 p z at zz
  change _ ≤ ∑ p ∈ P, F p at ss
  simp only [F,sum_add_distrib,← mul_sum,sumErr,← zz] at ss
  have eqn (ss : List MarkedFine) :
      -(r.unitMass n * (ss.map fun s => (-(markedMoney s.mainNum:ℝ)) *
        (markedPrefixH r n s.hi - markedPrefixH r n s.lo)).sum) =
      (ss.map fun s => r.unitMass n * (markedMoney s.mainNum:ℝ) *
        (markedPrefixH r n s.hi - markedPrefixH r n s.lo)).sum := by
    induction ss with
    | nil => simp
    | cons s ss ih => simp only [List.map_cons,List.sum_cons]; linarith only [ih]
  simp only [markedModel,markedSteps,hf,Bool.false_eq_true, ite_false, List.map_map,
    Function.comp_def,markedTerm,Rat.cast_neg]
  rw [eqn]
  linarith only [ss,budget]

end LegendreP2.Proofs.H27b
