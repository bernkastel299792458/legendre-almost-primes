import LegendreP2.Proofs.H25.FutureWheel37Scan

/-! S9 §5, L9 (row 37, wheel cells). All-translate bounds for windows of every
integer width, propagated through Buchstab's identity

  #{coprime to pW in [s,s+B)} = #{coprime to W in [s,s+B)} − #{coprime to W in [s',s'+m)},

where the second window is the multiples of `p` divided by `p` and
`⌊B/p⌋ ≤ m ≤ ⌈B/p⌉`. Upper and lower tables are lists indexed by the width. They
are produced by streaming functions, so the kernel never indexes into a list. -/
namespace LegendreP2.Proofs.H25.FutureWheel37Sieve
open Finset LegendreP2.Skeleton LegendreP2.Proofs.H25.FutureWheel37Scan

theorem wc_succ (W s B : ℕ) :
    wheelCount W s (B+1) = wheelCount W s B + (if (s+B).Coprime W then 1 else 0) := by
  unfold wheelCount
  rw [Finset.range_add_one, filter_insert]
  split
  · rw [card_insert_of_notMem (by simp)]
  · simp

theorem wc_mono (W s : ℕ) {a b : ℕ} (h : a ≤ b) : wheelCount W s a ≤ wheelCount W s b := by
  unfold wheelCount
  exact card_le_card (filter_subset_filter _ (range_mono h))

theorem wc_add (W s a b : ℕ) :
    wheelCount W s (a+b) = wheelCount W s a + wheelCount W (s+a) b := by
  induction b with
  | zero => simp [wheelCount]
  | succ b ih =>
    rw [← Nat.add_assoc, wc_succ, wc_succ, ih, Nat.add_assoc s a b]
    ring

theorem wc_zero (W s : ℕ) : wheelCount W s 0 = 0 := by simp [wheelCount]

/-- Number of multiples of `p` below `s+B`, as a ceiling quotient. -/
def ceilq (p s B : ℕ) : ℕ := (s + B + (p-1)) / p

theorem ceilq_succ {p : ℕ} (hp : 0 < p) (s B : ℕ) :
    ceilq p s (B+1) = ceilq p s B + (if p ∣ s+B then 1 else 0) ∧
    (p ∣ s+B → p * ceilq p s B = s+B) := by
  unfold ceilq
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hsub : p'.succ - 1 = p' := rfl
  rw [hsub]
  change (s + (B+1) + p') / (p'+1) = (s + B + p') / (p'+1) + (if (p'+1) ∣ s+B then 1 else 0) ∧
    ((p'+1) ∣ s+B → (p'+1) * ((s + B + p') / (p'+1)) = s+B)
  have hx := Nat.mod_add_div (s+B) (p'+1)
  have hr := Nat.mod_lt (s+B) hp
  set y := (s+B)/(p'+1) with hy
  set r := (s+B)%(p'+1) with hr'
  have e1 : s + B + p' = (r + p') + (p'+1)*y := by omega
  have e2 : s + (B+1) + p' = (r + p' + 1) + (p'+1)*y := by omega
  rw [e1, e2, Nat.add_mul_div_left _ _ hp, Nat.add_mul_div_left _ _ hp]
  by_cases h : (p'+1) ∣ s+B
  · have hr0 : r = 0 := (Nat.dvd_iff_mod_eq_zero).mp h
    have a1 : (r + p')/(p'+1) = 0 := Nat.div_eq_of_lt (by omega)
    have a2 : (r + p' + 1)/(p'+1) = 1 := by rw [hr0]; simp
    rw [a1, a2, if_pos h]
    refine ⟨by omega, fun _ => ?_⟩
    rw [Nat.zero_add]; omega
  · have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · exact absurd ((Nat.dvd_iff_mod_eq_zero).mpr h0) h
      · exact h0
    have a1 : (r + p')/(p'+1) = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have a2 : (r + p' + 1)/(p'+1) = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [a1, a2, if_neg h]
    exact ⟨by omega, fun h' => absurd h' h⟩

theorem buchstab {W p : ℕ} (hp : p.Prime) (hW : Nat.Coprime p W) (s B : ℕ) :
    ceilq p s 0 ≤ ceilq p s B ∧
    wheelCount W s B = wheelCount (p*W) s B +
      wheelCount W (ceilq p s 0) (ceilq p s B - ceilq p s 0) := by
  induction B with
  | zero => simp [wc_zero]
  | succ B ih =>
    obtain ⟨hle, heq⟩ := ih
    obtain ⟨hstep, hmul⟩ := ceilq_succ hp.pos s B
    have cop : (s+B).Coprime (p*W) ↔ ¬ p ∣ s+B ∧ (s+B).Coprime W := by
      rw [Nat.coprime_mul_iff_right]
      exact and_congr_left' (Nat.coprime_comm.trans hp.coprime_iff_not_dvd)
    by_cases hd : p ∣ s+B
    · have hm := hmul hd
      simp only [hd, ite_true] at hstep
      refine ⟨by omega, ?_⟩
      have e : ceilq p s (B+1) - ceilq p s 0 = (ceilq p s B - ceilq p s 0) + 1 := by omega
      rw [wc_succ, wc_succ, e, wc_succ, heq]
      have e2 : ceilq p s 0 + (ceilq p s B - ceilq p s 0) = ceilq p s B := by omega
      have c1 : ¬ (s+B).Coprime (p*W) := fun h => (cop.mp h).1 hd
      have c2 : (ceilq p s B).Coprime W ↔ (s+B).Coprime W := by
        rw [← hm, Nat.coprime_mul_iff_left]
        exact ⟨fun h => ⟨hW, h⟩, fun h => h.2⟩
      rw [e2]
      simp only [c1, ite_false, c2]
      ring
    · simp only [hd, ite_false, Nat.add_zero] at hstep
      refine ⟨by omega, ?_⟩
      rw [wc_succ, wc_succ, hstep, heq]
      have c1 : (s+B).Coprime (p*W) ↔ (s+B).Coprime W := by
        rw [cop]; exact ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩
      simp only [c1]
      ring

/-- Size of the divided window for a width `p*k+c`. -/
theorem ceilq_range {p : ℕ} (hp : 0 < p) (s k c : ℕ) (hc : c < p) :
    k ≤ ceilq p s (p*k+c) - ceilq p s 0 ∧
    ceilq p s (p*k+c) - ceilq p s 0 ≤ k + (if c = 0 then 0 else 1) := by
  unfold ceilq
  have e : s + (p*k+c) + (p-1) = (s + 0 + (p-1) + c) + p*k := by omega
  rw [e, Nat.add_mul_div_left _ _ hp]
  have h1 : (s + 0 + (p-1))/p ≤ (s + 0 + (p-1) + c)/p := Nat.div_le_div_right (by omega)
  have h2 : (s + 0 + (p-1) + c)/p ≤ (s + 0 + (p-1))/p + 1 := by
    rw [← Nat.add_div_right _ hp]
    exact Nat.div_le_div_right (by omega)
  by_cases h0 : c = 0
  · subst h0; simp
  · simp only [h0, ite_false]; omega

/-! ### Tables as lists -/

def UB (W : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | b, x :: xs => (∀ s, wheelCount W s b ≤ x) ∧ UB W (b+1) xs

def LB (W : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | b, x :: xs => (∀ s, x ≤ wheelCount W s b) ∧ LB W (b+1) xs

theorem UB_of_forall {W : ℕ} : ∀ (xs : List ℕ) (b : ℕ),
    (∀ j < xs.length, ∀ s, wheelCount W s (b+j) ≤ xs.getD j 0) → UB W b xs
  | [], _, _ => trivial
  | x :: xs, b, h => ⟨fun s => by simpa using h 0 (by simp) s,
      UB_of_forall xs (b+1) (fun j hj s => by
        have := h (j+1) (by simpa using hj) s
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)⟩

theorem LB_of_forall {W : ℕ} : ∀ (xs : List ℕ) (b : ℕ),
    (∀ j < xs.length, ∀ s, xs.getD j 0 ≤ wheelCount W s (b+j)) → LB W b xs
  | [], _, _ => trivial
  | x :: xs, b, h => ⟨fun s => by simpa using h 0 (by simp) s,
      LB_of_forall xs (b+1) (fun j hj s => by
        have := h (j+1) (by simpa using hj) s
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)⟩

theorem UB_append {W : ℕ} : ∀ (xs ys : List ℕ) (b : ℕ),
    UB W b xs → UB W (b + xs.length) ys → UB W b (xs ++ ys)
  | [], ys, b, _, h => by simpa using h
  | x :: xs, ys, b, h1, h2 => ⟨h1.1, UB_append xs ys (b+1) h1.2 (by
      simpa [Nat.add_assoc, Nat.add_comm 1 xs.length] using h2)⟩

theorem LB_append {W : ℕ} : ∀ (xs ys : List ℕ) (b : ℕ),
    LB W b xs → LB W (b + xs.length) ys → LB W b (xs ++ ys)
  | [], ys, b, _, h => by simpa using h
  | x :: xs, ys, b, h1, h2 => ⟨h1.1, LB_append xs ys (b+1) h1.2 (by
      simpa [Nat.add_assoc, Nat.add_comm 1 xs.length] using h2)⟩

theorem UB_shift {W N φ : ℕ} (hφ : ∀ s, wheelCount W s N ≤ φ) : ∀ (xs : List ℕ) (b : ℕ),
    UB W b xs → UB W (b+N) (xs.map (· + φ))
  | [], _, _ => trivial
  | x :: xs, b, h => ⟨fun s => by
      rw [wc_add]; exact Nat.add_le_add (h.1 s) (hφ _), by
      have := UB_shift hφ xs (b+1) h.2
      simpa [Nat.add_assoc, Nat.add_comm 1 N] using this⟩

theorem LB_shift {W N φ : ℕ} (hφ : ∀ s, φ ≤ wheelCount W s N) : ∀ (xs : List ℕ) (b : ℕ),
    LB W b xs → LB W (b+N) (xs.map (· + φ))
  | [], _, _ => trivial
  | x :: xs, b, h => ⟨fun s => by
      rw [wc_add]; exact Nat.add_le_add (h.1 s) (hφ _), by
      have := LB_shift hφ xs (b+1) h.2
      simpa [Nat.add_assoc, Nat.add_comm 1 N] using this⟩

/-- `q` consecutive copies of a block, each raised by `φ` over its predecessor. -/
def tile (φ : ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | q+1, cur => cur ++ tile φ q (cur.map (· + φ))

theorem tile_ub {W φ : ℕ} : ∀ (q : ℕ) (cur : List ℕ) (b : ℕ),
    (∀ s, wheelCount W s cur.length ≤ φ) → UB W b cur → UB W b (tile φ q cur)
  | 0, _, _, _, _ => trivial
  | q+1, cur, b, hφ, h => UB_append _ _ b h
      (tile_ub q _ _ (by simpa using hφ) (UB_shift hφ cur b h))

theorem tile_lb {W φ : ℕ} : ∀ (q : ℕ) (cur : List ℕ) (b : ℕ),
    (∀ s, φ ≤ wheelCount W s cur.length) → LB W b cur → LB W b (tile φ q cur)
  | 0, _, _, _, _ => trivial
  | q+1, cur, b, hφ, h => LB_append _ _ b h
      (tile_lb q _ _ (by simpa using hφ) (LB_shift hφ cur b h))

/-- Pointwise minimum with a second table (which may be shorter). -/
def tightHi : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => min x y :: tightHi xs ys

def tightLo : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => max x y :: tightLo xs ys

theorem tightHi_ub {W : ℕ} : ∀ (xs ys : List ℕ) (b : ℕ),
    UB W b xs → UB W b ys → UB W b (tightHi xs ys)
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, h, _ => h
  | x :: xs, y :: ys, b, h1, h2 =>
    ⟨fun s => le_min (h1.1 s) (h2.1 s), tightHi_ub xs ys (b+1) h1.2 h2.2⟩

theorem tightLo_lb {W : ℕ} : ∀ (xs ys : List ℕ) (b : ℕ),
    LB W b xs → LB W b ys → LB W b (tightLo xs ys)
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, h, _ => h
  | x :: xs, y :: ys, b, h1, h2 =>
    ⟨fun s => max_le (h1.1 s) (h2.1 s), tightLo_lb xs ys (b+1) h1.2 h2.2⟩

theorem UB_cons {W b x : ℕ} {xs : List ℕ} :
    UB W b (x :: xs) ↔ (∀ s, wheelCount W s b ≤ x) ∧ UB W (b+1) xs := Iff.rfl

theorem LB_cons {W b x : ℕ} {xs : List ℕ} :
    LB W b (x :: xs) ↔ (∀ s, x ≤ wheelCount W s b) ∧ LB W (b+1) xs := Iff.rfl

theorem UB_tail {W b : ℕ} {xs : List ℕ} (h : UB W b xs) : UB W (b+1) xs.tail := by
  cases xs with
  | nil => trivial
  | cons x xs => exact h.2

theorem LB_tail {W b : ℕ} {xs : List ℕ} (h : LB W b xs) : LB W (b+1) xs.tail := by
  cases xs with
  | nil => trivial
  | cons x xs => exact h.2

/-- Upper table after sieving by `p`. `ls` points at width `k` of the lower table,
and `c` is the residue of the current width modulo `p`. -/
def stepHi (p : ℕ) : List ℕ → List ℕ → ℕ → List ℕ
  | [], _, _ => []
  | h :: hs, ls, c =>
    (h - ls.headD 0) :: (if c+1 = p then stepHi p hs ls.tail 0 else stepHi p hs ls (c+1))

def pickSub (l : ℕ) : List ℕ → ℕ → ℕ
  | x :: _, 0 => l - x
  | _ :: y :: _, _+1 => l - y
  | _, _ => 0

/-- Lower table after sieving by `p`. `hq` points at width `k` of the upper table. -/
def stepLo (p : ℕ) : List ℕ → List ℕ → ℕ → List ℕ
  | [], _, _ => []
  | l :: ls, hq, c =>
    pickSub l hq c :: (if c+1 = p then stepLo p ls hq.tail 0 else stepLo p ls hq (c+1))

theorem stepHi_ub {W p : ℕ} (hp : p.Prime) (hW : Nat.Coprime p W) :
    ∀ (hs ls : List ℕ) (k c : ℕ), c < p → UB W (p*k+c) hs → LB W k ls →
      UB (p*W) (p*k+c) (stepHi p hs ls c) := by
  intro hs
  induction hs with
  | nil => intro ls k c _ _ _; trivial
  | cons h hs ih =>
    intro ls k c hc hU hL
    rw [stepHi, UB_cons]
    refine ⟨fun s => ?_, ?_⟩
    · obtain ⟨hle, heq⟩ := buchstab hp hW s (p*k+c)
      have hr := (ceilq_range hp.pos s k c hc).1
      have h1 : ls.headD 0 ≤ wheelCount W (ceilq p s 0) k := by
        cases ls with
        | nil => simp
        | cons l ls => exact hL.1 _
      have h2 := wc_mono W (ceilq p s 0) hr
      have h3 := hU.1 s
      omega
    · split
      · next he =>
        have e : p*k+c+1 = p*(k+1)+0 := by rw [Nat.mul_succ]; omega
        rw [e]
        exact ih _ _ _ hp.pos (by rw [← e]; exact hU.2) (LB_tail hL)
      · next he => exact ih _ k (c+1) (by omega) hU.2 hL

theorem pickSub_le {W k l : ℕ} {hq : List ℕ} (hU : UB W k hq) (c t m : ℕ)
    (hm : m ≤ k + (if c = 0 then 0 else 1)) : pickSub l hq c ≤ l - wheelCount W t m := by
  rcases hq with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;> rcases c with _ | c
  · simp [pickSub]
  · simp [pickSub]
  · simp only [pickSub]
    have := (wc_mono W t (by simpa using hm)).trans (hU.1 t)
    omega
  · simp [pickSub]
  · simp only [pickSub]
    have := (wc_mono W t (by simpa using hm)).trans (hU.1 t)
    omega
  · simp only [pickSub]
    have := (wc_mono W t (by simpa using hm)).trans (hU.2.1 t)
    omega

theorem stepLo_lb {W p : ℕ} (hp : p.Prime) (hW : Nat.Coprime p W) :
    ∀ (ls hq : List ℕ) (k c : ℕ), c < p → LB W (p*k+c) ls → UB W k hq →
      LB (p*W) (p*k+c) (stepLo p ls hq c) := by
  intro ls
  induction ls with
  | nil => intro hq k c _ _ _; trivial
  | cons l ls ih =>
    intro hq k c hc hL hU
    rw [stepLo, LB_cons]
    refine ⟨fun s => ?_, ?_⟩
    · obtain ⟨hle, heq⟩ := buchstab hp hW s (p*k+c)
      have hr := (ceilq_range hp.pos s k c hc).2
      have h1 := pickSub_le (l := l) hU c (ceilq p s 0) _ hr
      have h3 := hL.1 s
      omega
    · split
      · next he =>
        have e : p*k+c+1 = p*(k+1)+0 := by rw [Nat.mul_succ]; omega
        rw [e]
        exact ih _ _ _ hp.pos (by rw [← e]; exact hL.2) (UB_tail hU)
      · next he => exact ih _ k (c+1) (by omega) hL.2 hU

/-! ### The whole pipeline and the final comparison -/

def sieve (primes : List ℕ) (hs ls : List ℕ) : List ℕ × List ℕ :=
  primes.foldl (fun t p => (stepHi p t.1 t.2 0, stepLo p t.2 t.1 0)) (hs, ls)

def modulus (W : ℕ) (primes : List ℕ) : ℕ := primes.foldl (fun W p => p * W) W

def coprimeAll (W : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => Nat.beq (Nat.gcd p W) 1 && coprimeAll (p*W) ps

theorem sieve_sound : ∀ (primes : List ℕ) (W : ℕ) (hs ls : List ℕ),
    (∀ p ∈ primes, p.Prime) → coprimeAll W primes = true → UB W 0 hs → LB W 0 ls →
    UB (modulus W primes) 0 (sieve primes hs ls).1 ∧
      LB (modulus W primes) 0 (sieve primes hs ls).2 := by
  intro primes
  induction primes with
  | nil => intro W hs ls _ _ hU hL; exact ⟨hU, hL⟩
  | cons p ps ih =>
    intro W hs ls hp hc hU hL
    simp only [coprimeAll, Bool.and_eq_true] at hc
    have hW : Nat.Coprime p W := Nat.eq_of_beq_eq_true hc.1
    have pp := hp p List.mem_cons_self
    exact ih (p*W) _ _ (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hc.2
      (stepHi_ub pp hW hs ls 0 0 pp.pos hU hL) (stepLo_lb pp hW ls hs 0 0 pp.pos hL hU)

/-- Claims are `(gap, K)`: skip `gap` widths after the claimed one. -/
def Claims (W : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | b, c :: cs => (∀ s, wheelCount W s b ≤ c.2) ∧ Claims W (b+1+c.1) cs

def chk : List ℕ → ℕ → List (ℕ × ℕ) → Bool
  | [], _, cs => cs.isEmpty
  | _ :: hs, n+1, cs => chk hs n cs
  | h :: hs, 0, cs =>
    match cs with
    | [] => true
    | c :: cs' => Nat.ble h c.2 && chk hs c.1 cs'

theorem chk_sound {W : ℕ} : ∀ (hs : List ℕ) (b n : ℕ) (cs : List (ℕ × ℕ)),
    chk hs n cs = true → UB W b hs → Claims W (b+n) cs := by
  intro hs
  induction hs with
  | nil =>
    intro b n cs ok _
    cases cs with
    | nil => trivial
    | cons c cs => simp [chk] at ok
  | cons h hs ih =>
    intro b n cs ok hU
    cases n with
    | succ n =>
      have := ih (b+1) n cs (by simpa [chk] using ok) hU.2
      have e : b + (n+1) = b+1+n := by omega
      rw [e]; exact this
    | zero =>
      cases cs with
      | nil => trivial
      | cons c cs' =>
        simp only [chk, Bool.and_eq_true] at ok
        refine ⟨fun s => (hU.1 s).trans (Nat.le_of_ble_eq_true ok.1), ?_⟩
        exact ih (b+1) c.1 cs' ok.2 hU.2

/-- Absolute `(width, cap)` pairs of a gap-encoded claim list. -/
def absTable : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | b, c :: cs => (b, c.2) :: absTable (b+1+c.1) cs

theorem claims_abs {W : ℕ} : ∀ (cs : List (ℕ × ℕ)) (b : ℕ), Claims W b cs →
    ∀ c ∈ absTable b cs, ∀ s, wheelCount W s c.1 ≤ c.2
  | [], _, _ => by simp [absTable]
  | c :: cs, b, h => by
    intro d hd
    simp only [absTable, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact h.1
    · exact claims_abs cs _ h.2 d hd

end LegendreP2.Proofs.H25.FutureWheel37Sieve
