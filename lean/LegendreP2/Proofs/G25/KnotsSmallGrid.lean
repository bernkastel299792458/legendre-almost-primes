import LegendreP2.Proofs.G25.KnotsReceipt
import LegendreP2.Primes.FiniteGridSeven

/-! S9 audit9 §2. Check the small exterior knots by complete blocks of primes.
Each interval uses the strict prefixes at both ends. Two short extensions of
the certified F8 prefix at 59874 calibrate M from the given 11-tier. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton LegendreP2.Primes
open GridPoint

def smallMLo : ℚ := 26130 / 100000
def smallMHi : ℚ := 26274 / 100000

def stateStep (a b : GridPoint) : Bool := decide
  (a.x ≤ b.x ∧ 2 ≤ b.x ∧ b.x ≤ 1510^2 ∧
    a.h + bridgeSum gridScale a.x (b.x-a.x) = b.h ∧ b.logsOK = true)

theorem stateStep_sound {a b : GridPoint} (ck : stateStep a b = true) (sa : a.State) : b.State := by
  obtain ⟨hab,hb,hmax,hs,hl⟩ := of_decide_eq_true ck
  refine ⟨?_, logsOK_sound hl, hb, hmax⟩
  have hadd : a.x+(b.x-a.x)=b.x := by omega
  have h := fixedBlock_append gridScale 1510 bridgeMask 0 a.x (b.x-a.x)
  rw [hadd, Nat.zero_add, sa.prefix_eq, ← bridgeSum_eq _ a.x (b.x-a.x) (by omega)] at h
  exact h.trans hs

def strictHi (p : GridPoint) : ℚ := ((p.h+p.x : ℕ):ℚ)/gridScale

theorem strictHi_sound {p : GridPoint} (s : p.State) :
    LegendreP2.Hleft p.x ≤ (strictHi p:ℝ) := by
  obtain ⟨hp1,hp2⟩ := s.bounds
  have hadd : p.x-1+1=p.x := by omega
  have heq : ((p.x-1:ℕ):ℝ)+1=(p.x:ℝ) := by exact_mod_cast hadd
  have h := (fixedBlock_primeH (q:=gridScale) (b:=1510) (n:=p.x-1) (by decide) (by omega)).2
  rw [hadd,bridgeMask_eq,s.prefix_eq] at h
  rw [Primes.strict_on_cell (k:=p.x-1) (by linarith) (by linarith)]
  unfold strictHi
  push_cast
  rw [le_div_iff₀ (by norm_num [gridScale])]
  push_cast at h
  linarith only [h]

theorem calibration (pe : LegendreInputs.PrimeEstimates) {p : GridPoint}
    (s : p.State) (hk : (11 : ℚ) ≤ p.lLo) :
    (p.hLo-p.dHi-(1/11^3 : ℚ):ℚ) ≤ (LegendreInputs.mertensConstant : ℝ) ∧
      (LegendreInputs.mertensConstant:ℝ) ≤ (strictHi p-p.dLo+(1/11^3 : ℚ):ℚ) := by
  have hx : (0:ℝ)<p.x := by exact_mod_cast (show 0<p.x by have := s.bounds; omega)
  have hl : (11:ℝ) ≤ Real.log p.x := by
    apply le_trans _ s.logs.1
    exact_mod_cast hk
  have he := pe.h11 (p.x:ℝ) ((Real.le_log_iff_exp_le hx).mp hl)
  have hE := he.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0:ℝ)<11^3)
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤11) hl 3))
  simp only [hleft_eq_F8 _ hx.le, LegendreInputs.center, abs_le] at hE
  push_cast
  obtain ⟨h₁,h₂⟩ := hE
  constructor <;> linarith only [h₁,h₂,(h_bounds s).1,strictHi_sound s,s.logs.2.2.1,s.logs.2.2.2]

def smallEdge (a b : GridPoint) (fee : ℚ) : Bool :=
  stateStep a b && decide (-fee ≤ a.hLo - b.dHi - smallMHi ∧ strictHi b - a.dLo - smallMLo ≤ fee)

def SmallCovers (a b : GridPoint) (fee : ℚ) : Prop := a.State → b.State ∧
  ∀ x : ℝ, (a.x:ℝ) ≤ x → x ≤ (b.x:ℝ) →
    (smallMLo:ℝ) ≤ LegendreInputs.mertensConstant →
    LegendreInputs.mertensConstant ≤ (smallMHi:ℝ) → knotOK x fee

private theorem smallEdge_sound {a b : GridPoint} {fee : ℚ} (ck : smallEdge a b fee = true) :
    SmallCovers a b fee := by
  simp only [smallEdge,Bool.and_eq_true,decide_eq_true_eq] at ck
  intro sa
  have sb := stateStep_sound ck.1 sa
  refine ⟨sb, ?_⟩
  intro x hax hxb hM hM'
  have ha : (1:ℝ)<a.x := by exact_mod_cast sa.bounds.1
  have hx := ha.trans_le hax
  have mono (u v:ℝ) (hu:0≤u) (huv:u≤v) : LegendreP2.Hleft u ≤ LegendreP2.Hleft v := by
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro d h
    obtain ⟨hd,hp⟩ := (mem_primesLT_real hu).mp h
    exact (mem_primesLT_real (hu.trans huv)).mpr ⟨hd.trans_le huv,hp⟩
  have LL (u v:ℝ) (hu:1<u) (huv:u≤v) : Real.log (Real.log u) ≤ Real.log (Real.log v) :=
    Real.log_le_log (Real.log_pos hu) (Real.log_le_log (zero_lt_one.trans hu) huv)
  have left := sa.logs.2.2.1.trans (LL _ _ ha hax)
  have right := (LL _ _ hx hxb).trans sb.logs.2.2.2
  have hl := (h_bounds sa).1.trans (mono _ _ (by positivity) hax)
  have hr := (mono _ _ (zero_le_one.trans hx.le) hxb).trans (strictHi_sound sb)
  have H1 : -(fee:ℝ) ≤ (a.hLo:ℝ) - b.dHi - smallMHi := by exact_mod_cast ck.2.1
  have H2 : (strictHi b:ℝ) - a.dLo - smallMLo ≤ fee := by exact_mod_cast ck.2.2
  rw [knotOK,hleft_eq_F8 _ (zero_le_one.trans hx.le),abs_le]
  constructor <;> linarith only [hM,hM',left,right,hl,hr,H1,H2]

def smallTreeCheck (fee : ℚ) (a b : GridPoint) : GridTree → Bool
  | .leaf => smallEdge a b fee
  | .split m l r => smallTreeCheck fee a m l && smallTreeCheck fee m b r

theorem smallTree_sound (tree : GridTree) (fee : ℚ) (a b : GridPoint)
    (ck : smallTreeCheck fee a b tree = true) : SmallCovers a b fee := by
  induction tree generalizing a b with
  | leaf => exact smallEdge_sound ck
  | split m l r hl hr =>
    simp only [smallTreeCheck,Bool.and_eq_true] at ck
    obtain ⟨h₁,h₂⟩ := ck
    intro sa
    obtain ⟨sm,left⟩ := hl _ _ h₁ sa
    obtain ⟨sb,right⟩ := hr _ _ h₂ sm
    refine ⟨sb, fun x ha hb => ?_⟩
    by_cases cross : x ≤ (m.x:ℝ)
    · exact left x ha cross
    · exact right x (le_of_not_ge cross) hb

theorem ray_extend {a b : GridPoint} {fee next : ℚ} (sa : a.State) (seg : SmallCovers a b fee)
    (hle : next ≤ fee) (hM : (smallMLo:ℝ) ≤ LegendreInputs.mertensConstant)
    (hM' : LegendreInputs.mertensConstant ≤ (smallMHi:ℝ))
    (tail : ∀ x : ℝ, (b.x:ℝ) ≤ x → knotOK x next) :
    ∀ x : ℝ, (a.x:ℝ) ≤ x → knotOK x fee := by
  intro x hx
  by_cases hb : x ≤ b.x
  · exact (seg sa).2 x hx hb hM hM'
  · exact (tail x (le_of_not_ge hb)).trans (Rat.cast_le.mpr hle)

theorem ray_tail (pe : LegendreInputs.PrimeEstimates) {p : GridPoint} (sp : p.State)
    {fee : ℚ} (ht : 7 ≤ p.lLo) (hb : (5/2 : ℚ)/p.lLo^3 ≤ fee) :
    ∀ x : ℝ, (p.x:ℝ) ≤ x → knotOK x fee := by
  intro x hx
  have hp : (0:ℝ)<p.x := by exact_mod_cast (show 0<p.x by have := sp.bounds; omega)
  have hl := sp.logs.1.trans (Real.log_le_log hp hx)
  have ht' : (7:ℝ) ≤ p.lLo := by exact_mod_cast ht
  have he := pe.h7 x ((Real.le_log_iff_exp_le (hp.trans_le hx)).mp (ht'.trans hl))
  have hpos : (0:ℝ)<p.lLo := by linarith
  have hu := he.trans (div_le_div_of_nonneg_left (by norm_num) (pow_pos hpos 3)
    (pow_le_pow_left₀ hpos.le hl 3))
  have hc := Rat.cast_le (K:=ℝ) |>.2 hb
  push_cast at hc
  simpa only [knotOK,LegendreInputs.center,sub_add_eq_sub_sub] using hu.trans hc

theorem fee_of_ray {a : GridPoint} {fee : ℚ} (s : a.State)
    (pay : ∀ x : ℝ, (a.x:ℝ) ≤ x → knotOK x fee) : SmallCutFee a.lHi fee := by
  intro x hx
  apply pay
  have hp : (0:ℝ)<a.x := by exact_mod_cast (show 0<a.x by have := s.bounds; omega)
  exact ((Real.log_le_iff_le_exp hp).mp s.logs.2.1).trans hx

end LegendreP2.Proofs.G25
