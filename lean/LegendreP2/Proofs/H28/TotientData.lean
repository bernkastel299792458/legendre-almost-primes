import LegendreP2.Proofs.H28.CoefficientPrefix

/-! S7 JOINT_PROOF §II. One factor table bounds every reciprocal
totient in the twelve dyadic prefixes for every small prime class. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton Finset

structure TotientRow where
  prime : ℕ
  phi : ℕ
  present : Bool
  weight : ℕ
  deriving Inhabited

def totientRowOK (f : ℕ → TotientRow) (scale n : ℕ) : Prop :=
  let w := f n
  let p := w.prime
  let q := n/p
  if n=0 then True else if n=1 then w.present=true ∧ w.phi=1 ∧ scale ≤ w.weight
  else p.Prime ∧ n=p*q ∧ 0<q ∧ q<n ∧
    (if p ∣ q then w.present=false else w.present=(f q).present ∧ w.phi=(p-1)*(f q).phi) ∧
    (w.present=true → scale ≤ w.phi*w.weight)

instance (f : ℕ → TotientRow) (scale n : ℕ) : Decidable (totientRowOK f scale n) := by
  dsimp only [totientRowOK]
  split
  · exact inferInstanceAs (Decidable True)
  · split <;> infer_instance

theorem totientRow_sound (f : ℕ → TotientRow) (scale M : ℕ)
    (ok : ∀ n < M, totientRowOK f scale n) (n : ℕ) (lt : n < M) (sf : Squarefree n) :
    (f n).present=true ∧ (f n).phi=n.totient ∧ scale ≤ (f n).phi*(f n).weight := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ck := ok n lt
    have nz := sf.ne_zero
    unfold totientRowOK at ck
    rw [if_neg nz] at ck
    by_cases one : n=1
    · subst n
      simp only [if_true] at ck
      exact ⟨ck.1,by simpa using ck.2.1,by simpa only [ck.2.1,one_mul] using ck.2.2⟩
    rw [if_neg one] at ck
    let p := (f n).prime
    let q := n/p
    obtain ⟨prime,eq,qp,small,rec,weight⟩ := ck
    change n = p*q at eq
    have mulSF : Squarefree (p*q) := eq ▸ sf
    have cop := Nat.coprime_of_squarefree_mul mulSF
    have away := prime.coprime_iff_not_dvd.mp cop
    rw [if_neg away] at rec
    have prev := ih q small (small.trans lt) (mulSF.squarefree_of_dvd (dvd_mul_left q p))
    have present := rec.1.trans prev.1
    refine ⟨present,?_,weight present⟩
    calc
      _ = (p-1)*q.totient := rec.2.trans (congrArg ((p-1)*·) prev.2.1)
      _ = (p*q).totient := by rw [Nat.totient_mul cop,Nat.totient_prime (show p.Prime from prime)]
      _ = _ := congrArg Nat.totient eq.symm

def totientPrefixCap (f : ℕ → TotientRow) (t m : ℕ) : ℕ :=
  ∑ k ∈ (range m).filter (fun k => (f k).present=true ∧ t.Coprime k), (f k).weight

theorem totientPrefix_sound (f : ℕ → TotientRow) (scale M : ℕ) (s0 : 0 < scale)
    (ok : ∀ n < M, totientRowOK f scale n) (t m : ℕ) (bound : m ≤ M) :
    coprimePrefix m t ≤ (totientPrefixCap f t m:ℚ)/scale := by
  let S := (range m).filter (fun k => 0<k ∧ Squarefree k ∧ t.Coprime k)
  let T := (range m).filter (fun k => (f k).present=true ∧ t.Coprime k)
  have each (k : ℕ) (hk : k ∈ S) := totientRow_sound f scale M ok k
    ((mem_range.mp (mem_filter.mp hk).1).trans_le bound) (mem_filter.mp hk).2.2.1
  have inc : S ⊆ T := fun k hk => mem_filter.mpr
    ⟨(mem_filter.mp hk).1,(each k hk).1,(mem_filter.mp hk).2.2.2⟩
  unfold totientPrefixCap
  rw [Nat.cast_sum,sum_div]
  apply (sum_le_sum (s:=S) (g:=fun k => ((f k).weight:ℚ)/scale) (fun k hk => ?_)).trans
  · exact sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => by positivity)
  · have num := (each k hk).2.2
    rw [(each k hk).2.1] at num
    rw [inv_eq_one_div,div_le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr (mem_filter.mp hk).2.1)
      (by exact_mod_cast s0)]
    simpa only [one_mul,mul_one,mul_comm] using (show (scale:ℚ) ≤ ((k.totient:ℕ):ℚ)*(f k).weight by exact_mod_cast num)

#print axioms totientRow_sound
#print axioms totientPrefix_sound
end LegendreP2.Proofs.H28
