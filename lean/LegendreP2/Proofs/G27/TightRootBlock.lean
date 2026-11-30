import LegendreP2.Proofs.G27.TightPrimePaid
import LegendreP2.Proofs.G27.SupportFee

/-! S5 MAIN_S5 §5 and S7 EXTENSION_PROOF §4. The 34 Buchstab debits
on [339,340] all use the upper Rosser tree at the smaller, common cutoff
for that block. The total level and the prices come from replay_339.json.
The density witness and the signed Fourier estimate use the same tags. -/

noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

def rootBlockLo (i : Fin 34) : ℚ := (262 + (i.val:ℚ))/1600
def rootBlockHi (i : Fin 34) : ℚ := (263 + (i.val:ℚ))/1600
def rootBlockTotal (i : Fin 34) : ℚ :=
  if i.val < 3 then 1/2 else if i.val < 23 then 101/200 else 51/100
def rootBlockCut (i : Fin 34) (n : ℕ) := tightRow.cut n (rootBlockLo i)
def rootBlockLevel (i : Fin 34) (n : ℕ) :=
  Real.exp (((rootBlockTotal i - tightRow.tau * rootBlockHi i : ℚ) : ℝ) * logX n)
def rootBlockHeight (i : Fin 34) : ℕ := (tightRootCells.get ⟨i.val, i.isLt⟩).mainNum
def rootBlockPrimes (i : Fin 34) (n : ℕ) :=
  (tightRootAxis n).filter fun p => (tightPrice tightRootCells n p).group = i

private def layout (a : ℚ) (cs : List (TightCell 34)) : Bool :=
  match cs with
  | [] => decide (a = 37/200)
  | c :: rest =>
    decide (a = rootBlockLo c.group ∧ c.hi = rootBlockHi c.group ∧
      c.mainNum = rootBlockHeight c.group) && layout c.hi rest

private theorem layout_ok : layout (131/800) tightRootCells = true := by decide +kernel

private theorem locate (n p : ℕ) (a : ℚ) (cs : List (TightCell 34))
    (ht : layout a cs = true) (ha : tightRow.cut n a ≤ p) (hu : (p:ℝ) < tightRow.cut n (37/200)) :
    let c := tightPrice cs n p
    rootBlockCut c.group n ≤ p ∧ (p:ℝ) < tightRow.cut n (rootBlockHi c.group) ∧
      c.mainNum = rootBlockHeight c.group := by
  induction cs generalizing a with
  | nil =>
    have he := of_decide_eq_true (show decide (a=37/200) = true from ht)
    exact (not_lt_of_ge (he ▸ ha) hu).elim
  | cons c cs ih =>
    simp only [layout, Bool.and_eq_true, decide_eq_true_eq] at ht
    by_cases h : (p:ℝ) < tightRow.cut n c.hi
    · have ha' : rootBlockCut c.group n ≤ p := by
        simpa only [rootBlockCut, ← ht.1.1] using ha
      have hu' : (p:ℝ) < tightRow.cut n (rootBlockHi c.group) := ht.1.2.1 ▸ h
      simpa [tightPrice, h] using And.intro ha' (And.intro hu' ht.1.2.2)
    · simpa [tightPrice, h] using ih c.hi ht.2 (le_of_not_gt h)

theorem rootBlock_mem {i : Fin 34} {n p : ℕ} (hp : p ∈ rootBlockPrimes i n) :
    p.Prime ∧ rootBlockCut i n ≤ p ∧ (p:ℝ) < tightRow.cut n (rootBlockHi i) ∧
      (tightPrice tightRootCells n p).mainNum = rootBlockHeight i := by
  obtain ⟨hp', hi⟩ := mem_filter.mp hp
  obtain ⟨hp'', hl⟩ := mem_filter.mp hp'
  have h := Nat.mem_primesBelow.mp hp''
  have hhi : (p:ℝ) < tightRow.cut n (37/200) := Nat.lt_ceil.mp h.1
  have hb := locate n p _ _ layout_ok hl hhi
  dsimp only at hb
  rw [hi] at hb
  exact ⟨h.2, hb⟩

private theorem rootBlock_gt_two (i : Fin 34) (n : ℕ) (hc : tightRow.Contains (logX n)) :
    2 < rootBlockCut i n := by
  have h := hc.1
  rw [show tightRow.lo = 339 by rfl, Rat.cast_ofNat] at h
  have hx : 131/800 ≤ (rootBlockLo i : ℝ) := by
    change _ ≤ (((262 + (i.val:ℚ))/1600:ℚ):ℝ)
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) i.val]
  unfold rootBlockCut BandRow.cut BandRow.kernel
  dsimp only
  rw [← Real.exp_mul, show tightRow.tau = 13/25 by rfl]
  push_cast
  apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
  nlinarith only [h, mul_le_mul_of_nonneg_left hx (show 0 ≤ (13/25:ℝ)*logX n by linarith)]

private theorem quotientSift_antitone (n p : ℕ) {a b : ℝ} (hab : a ≤ b) :
    quotientSift n 0 p b ≤ quotientSift n 0 p a := by
  unfold quotientSift weightedTotal
  apply sum_le_sum
  intro m hm
  have hw : windowWeight n 0 m = 1 := by simp [windowWeight,hm]
  rw [hw, one_mul, one_mul]
  by_cases hd : p ∣ m
  · simp only [hd, ite_true]
    unfold siftIndicator
    split_ifs with hb ha ha
    · rfl
    · exact (ha (fun q hq => hab.trans (hb q hq))).elim
    · norm_num
    · rfl
  · simp [hd]

/-- One density witness for every prime of a whole block. -/
def TightRootBlockDensity (i : Fin 34) : Prop := OnRow tightRow fun n =>
  let b := rootBlockCut i n
  let Y := rootBlockLevel i n
  ∃ tags : ℕ → ℝ, ModulusCap .upper tags b Y (0.10331*Y) ∧
    (tightRow.kernel n).W * (n:ℝ) * densityMain .upper (oddPrimes b) tags Y ≤
      tightRow.unitMass n * (tightMoney (rootBlockHeight i) : ℝ)

/-- One signed Fourier budget for this entire block, uniformly in the
fixed inner coefficients. Thus the density witness can be used unchanged. -/
def TightRootBlockFourier (i : Fin 34) : Prop := OnRow tightRow fun n =>
  let b := rootBlockCut i n
  let Y := rootBlockLevel i n
  ∀ tags : ℕ → ℝ, ModulusCap .upper tags b Y (0.10331*Y) →
    (∑ p ∈ rootBlockPrimes i n,
      (tightRow.kernel n).W * treeLatticeError .upper n 0 p b tags Y) ≤
      tightRow.unitMass n * (tightRootFee i : ℝ)

theorem tightRootBlock_paid (rs : RosserAPI) (residue : type_of% residue_mass) (i : Fin 34)
    (main : TightRootBlockDensity i) (fourier : TightRootBlockFourier i) :
    OnRow tightRow fun n =>
      (∑ p ∈ (tightRootAxis n).filter (fun p => (tightPrice tightRootCells n p).group = i),
        (tightRootTerm n p - tightIdeal n p (tightPrice tightRootCells n p).mainNum)) ≤
        tightRow.unitMass n * (tightRootFee i : ℝ) := by
  intro n hn hc
  obtain ⟨tags, hcap, hm⟩ := main n hn hc
  apply le_trans _ (fourier n hn hc tags hcap)
  apply sum_le_sum
  intro p hp
  obtain ⟨hprime, hcut, _, hnum⟩ := rootBlock_mem hp
  have hW : 0 ≤ (tightRow.kernel n).W := by
    change 0 ≤ (tightRow.U:ℝ) - (tightRow.V:ℝ)
    exact sub_nonneg.mpr (Rat.cast_le.mpr (by decide +kernel))
  have ht := (quotientSift_antitone n p hcut).trans
    (quotientTree_bounds rs n 0 p (rootBlockCut i n) tags (rootBlockLevel i n)
      (rootBlock_gt_two i n hc)).2
  rw [quotientTree_expansion residue _ _ _ _ _ _ _ hn hprime.pos (by norm_num)] at ht
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hprime.pos
  have hden : (1-(0:ℝ))*(2*n)/(2*p) = (n:ℝ)/p := by ring
  rw [hden] at ht
  have h1 := mul_le_mul_of_nonneg_left ht hW
  have h2 := div_le_div_of_nonneg_right hm hp0.le
  unfold tightRootTerm tightIdeal
  rw [show tightRow.delta = 0 by rfl, Rat.cast_zero, hnum]
  linarith only [h1, h2, show (tightRow.kernel n).W * ((n:ℝ)/p *
      densityMain .upper (oddPrimes (rootBlockCut i n)) tags (rootBlockLevel i n) +
      treeLatticeError .upper n 0 p (rootBlockCut i n) tags (rootBlockLevel i n)) =
      ((tightRow.kernel n).W * n * densityMain .upper (oddPrimes (rootBlockCut i n))
        tags (rootBlockLevel i n))/p + (tightRow.kernel n).W *
      treeLatticeError .upper n 0 p (rootBlockCut i n) tags (rootBlockLevel i n) by ring]

end LegendreP2.Proofs.G27
