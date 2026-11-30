import LegendreP2.Proofs.H25.WheelSquareScaled

/-! S9 §5. Small independent kernel checks for support weights and residual
prime comparisons. In every block only multiples of the candidate prime are
summed. Each block supplies an opaque proof of its Boolean result. -/
namespace LegendreP2.Proofs.H25
open Finset

def squareChunk (p : ℕ → Bool) (size k : ℕ) : Bool :=
  (List.range' (size*k) size).all p

theorem squareChunk_at {p : ℕ → Bool} {size count : ℕ} (hs : 0 < size)
    (h : ∀ k < count, squareChunk p size k = true) {j : ℕ} (hj : j < size*count) :
    p j = true := by
  have hk : j/size < count := (Nat.div_lt_iff_lt_mul hs).mpr (by simpa only [mul_comm] using hj)
  apply List.all_eq_true.mp (h _ hk) j
  simp only [List.mem_range'_1]
  have he := Nat.mod_add_div j size
  have hm := Nat.mod_lt j hs
  omega

def phiAt (d : SquareData) (D : ℕ) (v : Array ℕ) (j : ℕ) : Bool :=
  decide (j < d.R → if 0 < j ∧ Squarefree j ∧ ∀ p ∈ j.primeFactors, p < d.C
    then D = scaledPhi v j * fastPhi j else scaledPhi v j = 0)

def primeAt (d : SquareData) (D : ℕ) (v : Array ℕ) (p : ℕ) : Bool :=
  let cap := ((p*intPrimeMass d.R v p:ℕ):ℚ)/(D*d.gramMin)
  decide (p < d.R → d.zMin ≤ p → p < d.C → p.Prime →
    cap ≤ 1 ∧ squareLogCap p/d.ellMin-d.vMin ≤ d.K*(1-cap)^2)

def scalarAt (d : SquareData) (D : ℕ) (v : Array ℕ) : Bool :=
  decide (1 < d.R ∧ 0 < d.C ∧ 0 < d.gramMin ∧ 0 ≤ d.K ∧ 0 < d.ellMin ∧
    d.gramMin ≤ (intPrimeMass d.R v 1 : ℚ)/D ∧
    (∑ j ∈ range d.R, if scaledPhi v j = 0 then 0 else j) ≤ d.momentMax)

theorem squareFromChunks (d : SquareData) (D : ℕ) (v : Array ℕ)
    (count size : ℕ) (hD : 0 < D) (hs : 0 < size) (hr : d.R ≤ size*count)
    (hphi : ∀ k < count, squareChunk (phiAt d D v) size k = true)
    (hp : ∀ k < count, squareChunk (primeAt d D v) size k = true)
    (scalar : scalarAt d D v = true) : d.check = true := by
  have phi (j : ℕ) (hj : j < d.R) := of_decide_eq_true
    (squareChunk_at hs hphi (hj.trans_le hr)) hj
  have valid : scaledPhiCheck d D v = true := by
    simp only [scaledPhiCheck,decide_eq_true_eq]
    exact ⟨hD,fun j hj => phi j (mem_range.mp hj)⟩
  have moment : (∑ j ∈ squareSupport d.R d.C, j) =
      ∑ j ∈ range d.R, if scaledPhi v j = 0 then 0 else j := by
    rw [squareSupport,sum_filter]
    apply sum_congr rfl
    intro j hj
    have h := phi j (mem_range.mp hj)
    by_cases hmem : 0 < j ∧ Squarefree j ∧ ∀ p ∈ j.primeFactors, p < d.C
    · rw [if_pos hmem] at h ⊢
      have hn : scaledPhi v j ≠ 0 := fun he => hD.ne' (by simpa only [he,zero_mul] using h)
      rw [if_neg hn]
    · rw [if_neg hmem] at h ⊢
      rw [if_pos h]
  apply scaledSupport_sound d D v valid
  · simp only [scaledSupportCheck,decide_eq_true_eq]
    simp only [scalarAt,decide_eq_true_eq] at scalar
    obtain ⟨r,c,g,k,l,G,m⟩ := scalar
    refine ⟨r,c,g,k,l,G,moment.trans_le m,?_⟩
    intro p hmem
    obtain ⟨hS,hz,hp'⟩ := mem_filter.mp hmem
    obtain ⟨hR,_,_,hC⟩ := mem_filter.mp hS
    have hpR := mem_range.mp hR
    have pc := hC p (hp'.mem_primeFactors (dvd_refl p) hp'.ne_zero)
    exact of_decide_eq_true (squareChunk_at hs hp (hpR.trans_le hr)) hpR hz pc hp'

end LegendreP2.Proofs.H25