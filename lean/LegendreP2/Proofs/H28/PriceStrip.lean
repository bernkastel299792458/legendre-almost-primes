import LegendreP2.Proofs.H28.PricePairs
import LegendreP2.Proofs.H28.PriceFinite
import LegendreP2.Proofs.G28.PairBudget

/-! S7 §IV. Price one marked-prime bin in its actual qp windows,
using a common secondary square and the reciprocal sum on that bin. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 Finset
noncomputable section

theorem fullCardMoment (sq : SelbergAPI) (N : ℕ) (hn : 1 < N) :
    let S := gramSupport N N
    (∑ l ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) l|) ≤ (N:ℝ)^2 := by
  let S := gramSupport N N
  have card : S.card ≤ N := by
    calc
      S.card ≤ (range ⌈(N:ℝ)⌉₊).card := card_le_card (filter_subset _ _)
      _ = _ := by simp
  exact (lcmAbs_le_card_sq sq S (fixedSupport_closed N hn)).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg S.card) (by exact_mod_cast card) 2)

theorem stripPrice (sq : SelbergAPI) (row : BandRow) (n q N : ℕ)
    (P : Finset ℕ) (w : ℕ → ℝ) (G E A M hMin R : ℝ)
    (hn : 0 < n) (hq : 0 < q) (large : 1 < N) (limit : N ≤ q)
    (hard : row.delta=0)
    (hG : 0 < G ∧ G ≤ gram (gramSupport N N))
    (hE : 0 ≤ E ∧ (∑ l ∈ lcmSupport (gramSupport N N),
      |lcmCoeff (gramSupport N N) (selbergCoeff (gramSupport N N)) l|) ≤ E)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hW : 0 < hMin ∧ hMin ≤ 2*(n:ℝ)/q)
    (members : ∀ p ∈ P, 0 < p ∧ 0 ≤ w p ∧ w p ≤ A)
    (rate : (∑ p ∈ P, (p:ℝ)⁻¹) ≤ R ∧ (P.card:ℝ) ≤ M*R) :
    (∑ p ∈ P, w p*quotientTotal row n (q*p) (fun b => siftIndicator b q)) ≤
      (2*(n:ℝ)/q)*(A*R*(1/G+M*E/hMin)) := by
  let H := 2*(n:ℝ)/q
  let S := gramSupport N N
  have hp : 0 ≤ H := hW.1.le.trans hW.2
  have inter := secondarySquares sq row n q P w (fun _ => S) (fun _ => G) (fun _ => E)
    hn hq hard (fun p pp => ⟨(members p pp).1,(members p pp).2.1⟩)
    (fun _ _ => fixedSupport_closed N large) (fun _ _ d hd a ha =>
      ((mem_filter.mp hd).2.2.2 a ha).trans_le (by exact_mod_cast limit))
    (fun _ _ => hG) (fun _ _ => hE.2)
  have rn : 0 ≤ R := (sum_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))).trans rate.1
  have moment : (P.card:ℝ)*E ≤ H*(M*R*E/hMin) := by
    calc
      _ ≤ M*R*E := mul_le_mul_of_nonneg_right rate.2 hE.1
      _ = hMin*(M*R*E/hMin) := by field_simp [hW.1.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hW.2
        (div_nonneg (mul_nonneg (mul_nonneg hM rn) hE.1) hW.1.le)
  apply inter.trans
  calc
    _ ≤ ∑ p ∈ P, A*(H/G*(p:ℝ)⁻¹+E) := by
      apply sum_le_sum
      intro p pp
      have h0 : 0 ≤ H/G*(p:ℝ)⁻¹+E := add_nonneg
        (mul_nonneg (div_nonneg hp hG.1.le) (inv_nonneg.mpr (Nat.cast_nonneg p))) hE.1
      apply le_trans _ (mul_le_mul_of_nonneg_right (members p pp).2.2 h0)
      apply le_of_eq
      dsimp [H]
      push_cast
      ring
    _ = A*(H/G*(∑ p ∈ P, (p:ℝ)⁻¹) + P.card*E) := by
      simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
    _ ≤ A*(H/G*R+H*(M*R*E/hMin)) := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left rate.1 (div_nonneg hp hG.1.le)) moment) hA
    _ = _ := by dsimp [H]; ring

#print axioms stripPrice
end
end LegendreP2.Proofs.H28
