import LegendreP2.Proofs.H23.SieveData
import LegendreP2.Proofs.H23.Buckets
import LegendreP2.Proofs.H23.Normalize

/-! S9 section 4. Arithmetic cell receipts and their interpretation on actual
square windows under a lower sieve at all certified divisor capacities. -/
namespace LegendreP2.Proofs.H23
open LegendreP2.Skeleton LegendreP2.Proofs.G23
noncomputable section

structure CellReceipt where
  slab : Slab
  rootK : ℕ
  buckets : List PricedBucket

def capacityOK (r : BandRow) (s : Slab) (k d : ℕ) : Prop :=
  (2:ℚ)^k*d ≤ ((1-r.delta)*(2*s.nMin))*32

instance (r : BandRow) (s : Slab) (k d : ℕ) : Decidable (capacityOK r s k d) := by
  unfold capacityOK
  infer_instance

def rootCredit (r : BandRow) (v : Array SieveEntry) (k : ℕ) : ℚ :=
  (r.U-r.V) * ((v[k]!).lo:ℚ) / 1000000000000

def CellReceipt.Check (c : CellReceipt) (i : TagIndex) (v : Array SieveEntry) (prec : ℕ) : Prop :=
  let r := (tagRow i).band
  c.slab.Valid r prec ∧ 1/5 ≤ r.delta ∧ r.delta ≤ 1/2 ∧ r.V ≤ r.U ∧
  c.rootK < 85 ∧ capacityOK r c.slab c.rootK 1 ∧
  rootQuote (tagRow i) ≤ r.tau*c.slab.lo*rootCredit r v c.rootK ∧
  c.buckets.Pairwise (fun a b => a.last < b.first) ∧
  (∀ b ∈ c.buckets, b.toMarkBucket.Valid r c.slab prec ∧ b.last+1 ≤ 65536 ∧
    b.k < 85 ∧ capacityOK r c.slab b.k b.last ∧ b.den = (v[b.k]!).lo) ∧
  markedQuote (tagRow i) ≤ r.tau*c.slab.lo*credits c.buckets

instance (c : CellReceipt) (i : TagIndex) (v : Array SieveEntry) (prec : ℕ) :
    Decidable (c.Check i v prec) := by unfold CellReceipt.Check; dsimp only; infer_instance

private theorem capacity_real {r : BandRow} {s : Slab} {k d p n : ℕ}
    (h : capacityOK r s k d) (hp : p ≤ d) (hn : (s.nMin:ℝ) ≤ n)
    (hδ : (r.delta:ℝ) ≤ 1/2) :
    (2:ℝ)^k*p ≤ ((1-(r.delta:ℝ))*(2*n))*32 := by
  have hv := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hv
  have hδ' : 0 ≤ 1-(r.delta:ℝ) := by linarith
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp) (by positivity)).trans
    (hv.trans (by gcongr))

def TableLower (top : ℕ) (v : Array SieveEntry) : Prop :=
  ∀ (n d k : ℕ) (δ Z : ℝ), 0 < n → 0 < d → 1/5 ≤ δ ∧ δ ≤ 1/2 →
    k < 85 → (2:ℝ)^k * d ≤ ((1-δ)*(2*n))*32 → Z ≤ (top:ℝ) →
    ((1-δ)*(2*n)/(d:ℝ)) * (((v[k]!).lo:ℝ)/1000000000000) ≤
      weightedTotal n δ (divisorTarget d Z)

theorem cell_bounds_of_lower (i : TagIndex) (j : Fin (cellCount i)) (c : CellReceipt)
    (v : Array SieveEntry) (prec : ℕ) (hv : TableLower c.slab.top v)
    (h : c.Check i v prec) (hcov : c.slab.CoversCell i j) :
    RootCellBound i j ∧ MarkedCellBound i j := by
  let r := (tagRow i).band
  obtain ⟨hg,hδ0,hδ1,hVU,hK,hCap,hroot,hord,hb,hmark⟩ := h
  have hδ : (1/5:ℝ) ≤ (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2 := by
    have left := (Rat.cast_le (K := ℝ)).mpr hδ0
    have right := (Rat.cast_le (K := ℝ)).mpr hδ1
    push_cast at left right
    exact ⟨left, right⟩
  have hW : 0 ≤ r.U-r.V := sub_nonneg.mpr hVU
  have hH (n : ℕ) : 0 ≤ windowMass r n := by
    have h : 0 ≤ 1-(r.delta:ℝ) := by linarith only [hδ.2]
    exact mul_nonneg h (by positivity)
  constructor
  · intro n hn _ hj
    have hL := bounds_of_cell hcov hj
    obtain ⟨hZ,hN⟩ := slab_bounds hg hn hL
    have cap := capacity_real hCap (show 1 ≤ 1 by decide) hN hδ.2
    have hl := hv n 1 c.rootK r.delta (r.kernel n).Z hn (by decide) hδ hK cap hZ
    simp only [Nat.cast_one, div_one] at hl
    rw [root_mass_eq]
    apply le_trans (normalize_price (hH n) hg.2.1 hg.1 hL
      (show 0 ≤ rootCredit r v c.rootK by unfold rootCredit; positivity) hroot)
    have scaled := mul_le_mul_of_nonneg_left hl (Rat.cast_nonneg.mpr hW)
    convert scaled using 1 <;> simp only [rootCredit, windowMass, Rat.cast_mul, Rat.cast_div,
      Rat.cast_ofNat,Rat.cast_natCast] <;> ring
  · intro n hn hc hj
    have hL := bounds_of_cell hcov hj
    obtain ⟨hZ,hN⟩ := slab_bounds hg hn hL
    have hcredit : 0 ≤ credits c.buckets := by
      unfold credits
      apply List.sum_nonneg
      intro x hx
      obtain ⟨b,hm,rfl⟩ := List.mem_map.mp hx
      have hw := (hb b hm).1.2.2.2.2.1
      unfold PricedBucket.credit
      positivity
    apply le_trans (normalize_price (hH n) hg.2.1 hg.1 hL hcredit hmark)
    apply buckets_lower c.buckets hg hL hc (hH n) hord (fun b hm =>
      ⟨(hb b hm).1, (hb b hm).2.1⟩)
    intro b hm p hp
    obtain ⟨_,ht,hk,hd,he⟩ := hb b hm
    obtain ⟨_,hu,hpr⟩ := (mem_primeList ht).mp hp
    rw [he]
    exact hv n p b.k r.delta (r.kernel n).Z hn hpr.pos hδ hk
      (capacity_real hd (by omega : p ≤ b.last) hN hδ.2) hZ

end
end LegendreP2.Proofs.H23
