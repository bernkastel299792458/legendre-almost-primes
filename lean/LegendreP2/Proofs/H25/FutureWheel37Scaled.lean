import LegendreP2.Proofs.H25.FutureWheel37Sieve

/-! S9 §5, L9 (row 37, wheel cells). The Buchstab tables of `FutureWheel37Sieve` on a
grid of widths `u, 2u, 3u, …`. The divided window of a width `u*(p*k+c)` has at least
`u*k` and at most `u*(k+1)` terms (exactly `u*k` when `c = 0`), so the same streaming
functions remain valid; monotonicity of the counts absorbs the rounding. This keeps
the lists short when the widths are large. -/
namespace LegendreP2.Proofs.H25.FutureWheel37Scaled
open Finset LegendreP2.Skeleton LegendreP2.Proofs.H25.FutureWheel37Sieve

theorem ceilq_mul {p : ℕ} (hp : 0 < p) (s k : ℕ) : ceilq p s (p*k) = ceilq p s 0 + k := by
  unfold ceilq
  have e : s + p*k + (p-1) = (s + 0 + (p-1)) + p*k := by omega
  rw [e, Nat.add_mul_div_left _ _ hp]

theorem ceilq_mono (p s : ℕ) {a b : ℕ} (h : a ≤ b) : ceilq p s a ≤ ceilq p s b :=
  Nat.div_le_div_right (by omega)

def UBu (u W : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | b, x :: xs => (∀ s, wheelCount W s (u*b) ≤ x) ∧ UBu u W (b+1) xs

def LBu (u W : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | b, x :: xs => (∀ s, x ≤ wheelCount W s (u*b)) ∧ LBu u W (b+1) xs

theorem UBu_cons {u W b x : ℕ} {xs : List ℕ} :
    UBu u W b (x :: xs) ↔ (∀ s, wheelCount W s (u*b) ≤ x) ∧ UBu u W (b+1) xs := Iff.rfl

theorem LBu_cons {u W b x : ℕ} {xs : List ℕ} :
    LBu u W b (x :: xs) ↔ (∀ s, x ≤ wheelCount W s (u*b)) ∧ LBu u W (b+1) xs := Iff.rfl

theorem UBu_tail {u W b : ℕ} {xs : List ℕ} (h : UBu u W b xs) : UBu u W (b+1) xs.tail := by
  cases xs with
  | nil => trivial
  | cons x xs => exact h.2

theorem LBu_tail {u W b : ℕ} {xs : List ℕ} (h : LBu u W b xs) : LBu u W (b+1) xs.tail := by
  cases xs with
  | nil => trivial
  | cons x xs => exact h.2

/-- Keep the entries whose index is a multiple of `u`; `n` entries are skipped first. -/
def decAux (u : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, x :: xs => x :: decAux u (u-1) xs
  | n+1, _ :: xs => decAux u n xs

theorem dec_ub {u W : ℕ} (hu : 0 < u) : ∀ (xs : List ℕ) (B n b : ℕ), B + n = u*b →
    UB W B xs → UBu u W b (decAux u n xs) := by
  intro xs
  induction xs with
  | nil => intro B n b _ _; cases n <;> trivial
  | cons x xs ih =>
    intro B n b e h
    cases n with
    | zero =>
      rw [decAux, UBu_cons]
      have eB : B = u*b := by omega
      refine ⟨fun s => eB ▸ h.1 s, ih (B+1) (u-1) (b+1) ?_ h.2⟩
      rw [Nat.mul_succ]; omega
    | succ n =>
      rw [decAux]
      exact ih (B+1) n b (by omega) h.2

theorem dec_lb {u W : ℕ} (hu : 0 < u) : ∀ (xs : List ℕ) (B n b : ℕ), B + n = u*b →
    LB W B xs → LBu u W b (decAux u n xs) := by
  intro xs
  induction xs with
  | nil => intro B n b _ _; cases n <;> trivial
  | cons x xs ih =>
    intro B n b e h
    cases n with
    | zero =>
      rw [decAux, LBu_cons]
      have eB : B = u*b := by omega
      refine ⟨fun s => eB ▸ h.1 s, ih (B+1) (u-1) (b+1) ?_ h.2⟩
      rw [Nat.mul_succ]; omega
    | succ n =>
      rw [decAux]
      exact ih (B+1) n b (by omega) h.2

theorem tightHi_ubu {u W : ℕ} : ∀ (xs ys : List ℕ) (b : ℕ),
    UBu u W b xs → UBu u W b ys → UBu u W b (tightHi xs ys)
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, h, _ => h
  | x :: xs, y :: ys, b, h1, h2 =>
    ⟨fun s => le_min (h1.1 s) (h2.1 s), tightHi_ubu xs ys (b+1) h1.2 h2.2⟩

theorem tightLo_lbu {u W : ℕ} : ∀ (xs ys : List ℕ) (b : ℕ),
    LBu u W b xs → LBu u W b ys → LBu u W b (tightLo xs ys)
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, h, _ => h
  | x :: xs, y :: ys, b, h1, h2 =>
    ⟨fun s => max_le (h1.1 s) (h2.1 s), tightLo_lbu xs ys (b+1) h1.2 h2.2⟩

theorem stepHi_ubu {u W p : ℕ} (hp : p.Prime) (hW : Nat.Coprime p W) :
    ∀ (hs ls : List ℕ) (k c : ℕ), c < p → UBu u W (p*k+c) hs → LBu u W k ls →
      UBu u (p*W) (p*k+c) (stepHi p hs ls c) := by
  intro hs
  induction hs with
  | nil => intro ls k c _ _ _; trivial
  | cons h hs ih =>
    intro ls k c hc hU hL
    rw [stepHi, UBu_cons]
    refine ⟨fun s => ?_, ?_⟩
    · obtain ⟨hle, heq⟩ := buchstab hp hW s (u*(p*k+c))
      have e : u*(p*k+c) = p*(u*k) + u*c := by ring
      have hm := ceilq_mono p s (show p*(u*k) ≤ u*(p*k+c) by omega)
      rw [ceilq_mul hp.pos] at hm
      have h1 : ls.headD 0 ≤ wheelCount W (ceilq p s 0) (u*k) := by
        cases ls with
        | nil => simp
        | cons l ls => exact hL.1 _
      have h2 := wc_mono W (ceilq p s 0)
        (show u*k ≤ ceilq p s (u*(p*k+c)) - ceilq p s 0 by omega)
      have h3 := hU.1 s
      omega
    · split
      · next he =>
        have e : p*k+c+1 = p*(k+1)+0 := by rw [Nat.mul_succ]; omega
        rw [e]
        exact ih _ _ _ hp.pos (by rw [← e]; exact hU.2) (LBu_tail hL)
      · next he => exact ih _ k (c+1) (by omega) hU.2 hL

theorem pickSub_leu {u W k l : ℕ} {hq : List ℕ} (hU : UBu u W k hq) (c t m : ℕ)
    (hm : m ≤ u*(k + (if c = 0 then 0 else 1))) :
    pickSub l hq c ≤ l - wheelCount W t m := by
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

theorem stepLo_lbu {u W p : ℕ} (hp : p.Prime) (hW : Nat.Coprime p W) :
    ∀ (ls hq : List ℕ) (k c : ℕ), c < p → LBu u W (p*k+c) ls → UBu u W k hq →
      LBu u (p*W) (p*k+c) (stepLo p ls hq c) := by
  intro ls
  induction ls with
  | nil => intro hq k c _ _ _; trivial
  | cons l ls ih =>
    intro hq k c hc hL hU
    rw [stepLo, LBu_cons]
    refine ⟨fun s => ?_, ?_⟩
    · obtain ⟨hle, heq⟩ := buchstab hp hW s (u*(p*k+c))
      have hb : u*(p*k+c) ≤ p*(u*(k + (if c = 0 then 0 else 1))) := by
        by_cases h0 : c = 0
        · subst h0
          simp only [if_true, Nat.add_zero]
          exact le_of_eq (by ring)
        · simp only [h0, if_false]
          calc u*(p*k+c) ≤ u*(p*k+p) := Nat.mul_le_mul_left u (by omega)
            _ = p*(u*(k+1)) := by ring
      have hm := ceilq_mono p s hb
      rw [ceilq_mul hp.pos] at hm
      have h1 := pickSub_leu (l := l) hU c (ceilq p s 0)
        (ceilq p s (u*(p*k+c)) - ceilq p s 0) (by omega)
      have h3 := hL.1 s
      omega
    · split
      · next he =>
        have e : p*k+c+1 = p*(k+1)+0 := by rw [Nat.mul_succ]; omega
        rw [e]
        exact ih _ _ _ hp.pos (by rw [← e]; exact hL.2) (UBu_tail hU)
      · next he => exact ih _ k (c+1) (by omega) hL.2 hU

theorem sieve_sound_u {u : ℕ} : ∀ (primes : List ℕ) (W : ℕ) (hs ls : List ℕ),
    (∀ p ∈ primes, p.Prime) → coprimeAll W primes = true → UBu u W 0 hs → LBu u W 0 ls →
    UBu u (modulus W primes) 0 (sieve primes hs ls).1 ∧
      LBu u (modulus W primes) 0 (sieve primes hs ls).2 := by
  intro primes
  induction primes with
  | nil => intro W hs ls _ _ hU hL; exact ⟨hU, hL⟩
  | cons p ps ih =>
    intro W hs ls hp hc hU hL
    simp only [coprimeAll, Bool.and_eq_true] at hc
    have hW : Nat.Coprime p W := Nat.eq_of_beq_eq_true hc.1
    have pp := hp p List.mem_cons_self
    exact ih (p*W) _ _ (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hc.2
      (stepHi_ubu pp hW hs ls 0 0 pp.pos hU hL) (stepLo_lbu pp hW ls hs 0 0 pp.pos hL hU)

/-- Claims are `(gap, K)` on the grid: skip `gap` grid points after the claimed one. -/
def ClaimsU (u W : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | b, c :: cs => (∀ s, wheelCount W s (u*b) ≤ c.2) ∧ ClaimsU u W (b+1+c.1) cs

theorem chk_sound_u {u W : ℕ} : ∀ (hs : List ℕ) (b n : ℕ) (cs : List (ℕ × ℕ)),
    chk hs n cs = true → UBu u W b hs → ClaimsU u W (b+n) cs := by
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

/-- Absolute `(width, cap)` pairs of a gap-encoded claim list on the grid. -/
def absTableU (u : ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | b, c :: cs => (u*b, c.2) :: absTableU u (b+1+c.1) cs

theorem claims_abs_u {u W : ℕ} : ∀ (cs : List (ℕ × ℕ)) (b : ℕ), ClaimsU u W b cs →
    ∀ c ∈ absTableU u b cs, ∀ s, wheelCount W s c.1 ≤ c.2
  | [], _, _ => by simp [absTableU]
  | c :: cs, b, h => by
    intro d hd
    simp only [absTableU, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact h.1
    · exact claims_abs_u cs _ h.2 d hd

/-- `q` copies of a block; the `i`-th copy is raised by `off + i*φ`. -/
def tileOff (φ : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | q+1, off, cur => cur.map (· + off) ++ tileOff φ q (off+φ) cur

theorem tileOff_ub {W φ : ℕ} (cur : List ℕ) (hφ : ∀ s, wheelCount W s cur.length ≤ φ) :
    ∀ (q off b : ℕ), UB W b (cur.map (· + off)) → UB W b (tileOff φ q off cur)
  | 0, _, _, _ => trivial
  | q+1, off, b, h => by
    rw [tileOff]
    refine UB_append _ _ b h (tileOff_ub cur hφ q (off+φ) _ ?_)
    have := UB_shift hφ (cur.map (· + off)) b h
    rw [List.length_map]
    simpa [List.map_map, Function.comp_def, Nat.add_assoc] using this

theorem tileOff_lb {W φ : ℕ} (cur : List ℕ) (hφ : ∀ s, φ ≤ wheelCount W s cur.length) :
    ∀ (q off b : ℕ), LB W b (cur.map (· + off)) → LB W b (tileOff φ q off cur)
  | 0, _, _, _ => trivial
  | q+1, off, b, h => by
    rw [tileOff]
    refine LB_append _ _ b h (tileOff_lb cur hφ q (off+φ) _ ?_)
    have := LB_shift hφ (cur.map (· + off)) b h
    rw [List.length_map]
    simpa [List.map_map, Function.comp_def, Nat.add_assoc] using this

/-- The whole pipeline on the grid `u`: tile the base block of modulus `W₀`, sieve by
`first`, tighten with the two exact tables of the intermediate modulus, sieve by `rest`. -/
def pipeline (u q φ : ℕ) (hi0 lo0 first hi1 lo1 rest : List ℕ) : List ℕ × List ℕ :=
  let a := sieve first (decAux u 0 (tileOff φ q 0 hi0)) (decAux u 0 (tileOff φ q 0 lo0))
  sieve rest (tightHi a.1 (decAux u 0 hi1)) (tightLo a.2 (decAux u 0 lo1))

theorem pipeline_sound {u q φ W₀ : ℕ} {hi0 lo0 first hi1 lo1 rest : List ℕ} (hu : 0 < u)
    (h0 : UB W₀ 0 hi0) (l0 : LB W₀ 0 lo0)
    (fh : ∀ s, wheelCount W₀ s hi0.length ≤ φ) (fl : ∀ s, φ ≤ wheelCount W₀ s lo0.length)
    (p1 : ∀ p ∈ first, p.Prime) (c1 : coprimeAll W₀ first = true)
    (h1 : UB (modulus W₀ first) 0 hi1) (l1 : LB (modulus W₀ first) 0 lo1)
    (p2 : ∀ p ∈ rest, p.Prime) (c2 : coprimeAll (modulus W₀ first) rest = true) :
    UBu u (modulus (modulus W₀ first) rest) 0
      (pipeline u q φ hi0 lo0 first hi1 lo1 rest).1 := by
  have a0 : UB W₀ 0 (tileOff φ q 0 hi0) := tileOff_ub hi0 fh q 0 0 (by simpa using h0)
  have b0 : LB W₀ 0 (tileOff φ q 0 lo0) := tileOff_lb lo0 fl q 0 0 (by simpa using l0)
  have s1 := sieve_sound_u (u := u) first W₀ _ _ p1 c1
    (dec_ub hu _ 0 0 0 (by simp) a0) (dec_lb hu _ 0 0 0 (by simp) b0)
  exact (sieve_sound_u (u := u) rest _ _ _ p2 c2
    (tightHi_ubu _ _ 0 s1.1 (dec_ub hu _ 0 0 0 (by simp) h1))
    (tightLo_lbu _ _ 0 s1.2 (dec_lb hu _ 0 0 0 (by simp) l1))).1

/-! ### Tiling directly on the grid (for steps `u` dividing the base period) -/

theorem UBu_append {u W : ℕ} : ∀ (xs ys : List ℕ) (b : ℕ),
    UBu u W b xs → UBu u W (b + xs.length) ys → UBu u W b (xs ++ ys)
  | [], ys, b, _, h => by simpa using h
  | x :: xs, ys, b, h1, h2 => ⟨h1.1, UBu_append xs ys (b+1) h1.2 (by
      simpa [Nat.add_assoc, Nat.add_comm 1 xs.length] using h2)⟩

theorem LBu_append {u W : ℕ} : ∀ (xs ys : List ℕ) (b : ℕ),
    LBu u W b xs → LBu u W (b + xs.length) ys → LBu u W b (xs ++ ys)
  | [], ys, b, _, h => by simpa using h
  | x :: xs, ys, b, h1, h2 => ⟨h1.1, LBu_append xs ys (b+1) h1.2 (by
      simpa [Nat.add_assoc, Nat.add_comm 1 xs.length] using h2)⟩

theorem UBu_shift {u W N φ : ℕ} (hφ : ∀ s, wheelCount W s (u*N) ≤ φ) : ∀ (xs : List ℕ) (b : ℕ),
    UBu u W b xs → UBu u W (b+N) (xs.map (· + φ))
  | [], _, _ => trivial
  | x :: xs, b, h => ⟨fun s => by
      rw [Nat.mul_add, wc_add]; exact Nat.add_le_add (h.1 s) (hφ _), by
      have := UBu_shift hφ xs (b+1) h.2
      simpa [Nat.add_assoc, Nat.add_comm 1 N] using this⟩

theorem LBu_shift {u W N φ : ℕ} (hφ : ∀ s, φ ≤ wheelCount W s (u*N)) : ∀ (xs : List ℕ) (b : ℕ),
    LBu u W b xs → LBu u W (b+N) (xs.map (· + φ))
  | [], _, _ => trivial
  | x :: xs, b, h => ⟨fun s => by
      rw [Nat.mul_add, wc_add]; exact Nat.add_le_add (h.1 s) (hφ _), by
      have := LBu_shift hφ xs (b+1) h.2
      simpa [Nat.add_assoc, Nat.add_comm 1 N] using this⟩

theorem tileOff_ubu {u W φ : ℕ} (cur : List ℕ) (hφ : ∀ s, wheelCount W s (u*cur.length) ≤ φ) :
    ∀ (q off b : ℕ), UBu u W b (cur.map (· + off)) → UBu u W b (tileOff φ q off cur)
  | 0, _, _, _ => trivial
  | q+1, off, b, h => by
    rw [tileOff]
    refine UBu_append _ _ b h (tileOff_ubu cur hφ q (off+φ) _ ?_)
    have := UBu_shift hφ (cur.map (· + off)) b h
    rw [List.length_map]
    simpa [List.map_map, Function.comp_def, Nat.add_assoc] using this

theorem tileOff_lbu {u W φ : ℕ} (cur : List ℕ) (hφ : ∀ s, φ ≤ wheelCount W s (u*cur.length)) :
    ∀ (q off b : ℕ), LBu u W b (cur.map (· + off)) → LBu u W b (tileOff φ q off cur)
  | 0, _, _, _ => trivial
  | q+1, off, b, h => by
    rw [tileOff]
    refine LBu_append _ _ b h (tileOff_lbu cur hφ q (off+φ) _ ?_)
    have := LBu_shift hφ (cur.map (· + off)) b h
    rw [List.length_map]
    simpa [List.map_map, Function.comp_def, Nat.add_assoc] using this

/-- As `pipeline`, but the base block is put on the grid first and tiled there. -/
def pipelineT (u q φ : ℕ) (hi0 lo0 first hi1 lo1 rest : List ℕ) : List ℕ × List ℕ :=
  let a := sieve first (tileOff φ q 0 (decAux u 0 hi0)) (tileOff φ q 0 (decAux u 0 lo0))
  sieve rest (tightHi a.1 (decAux u 0 hi1)) (tightLo a.2 (decAux u 0 lo1))

theorem pipelineT_sound {u q φ W₀ : ℕ} {hi0 lo0 first hi1 lo1 rest : List ℕ} (hu : 0 < u)
    (h0 : UB W₀ 0 hi0) (l0 : LB W₀ 0 lo0)
    (fh : ∀ s, wheelCount W₀ s (u*(decAux u 0 hi0).length) ≤ φ)
    (fl : ∀ s, φ ≤ wheelCount W₀ s (u*(decAux u 0 lo0).length))
    (p1 : ∀ p ∈ first, p.Prime) (c1 : coprimeAll W₀ first = true)
    (h1 : UB (modulus W₀ first) 0 hi1) (l1 : LB (modulus W₀ first) 0 lo1)
    (p2 : ∀ p ∈ rest, p.Prime) (c2 : coprimeAll (modulus W₀ first) rest = true) :
    UBu u (modulus (modulus W₀ first) rest) 0
      (pipelineT u q φ hi0 lo0 first hi1 lo1 rest).1 := by
  have a0 : UBu u W₀ 0 (tileOff φ q 0 (decAux u 0 hi0)) :=
    tileOff_ubu _ fh q 0 0 (by simpa using dec_ub hu _ 0 0 0 (by simp) h0)
  have b0 : LBu u W₀ 0 (tileOff φ q 0 (decAux u 0 lo0)) :=
    tileOff_lbu _ fl q 0 0 (by simpa using dec_lb hu _ 0 0 0 (by simp) l0)
  have s1 := sieve_sound_u (u := u) first W₀ _ _ p1 c1 a0 b0
  exact (sieve_sound_u (u := u) rest _ _ _ p2 c2
    (tightHi_ubu _ _ 0 s1.1 (dec_ub hu _ 0 0 0 (by simp) h1))
    (tightLo_lbu _ _ 0 s1.2 (dec_lb hu _ 0 0 0 (by simp) l1))).1

end LegendreP2.Proofs.H25.FutureWheel37Scaled
