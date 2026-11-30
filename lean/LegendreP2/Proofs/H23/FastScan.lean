import LegendreP2.Proofs.H23.SieveData

/-! S9 §4. Fixed-width storage for all 85 dyadic-capacity prices.
The single natural number forces each preceding sieve state before the
next block reads its entries. Each component has 48 bits. -/

namespace LegendreP2.Proofs.H23

private abbrev base : ℕ := 281474976710656

def packedEntry (v k : ℕ) : SieveEntry :=
  let a := v >>> (96*(84-k))
  ⟨a % base, (a >>> 48) % base⟩

private def encode (f : ℕ → SieveEntry) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let a := f n
    (encode f n <<< 96) + (a.hi <<< 48) + a.lo

def packArray (v : Array SieveEntry) : ℕ :=
  encode (fun i => v[i]!) 85

def packedStep (v p : ℕ) : ℕ :=
  let s := sieveShift p
  encode (fun k =>
    let z := packedEntry v k
    if s ≤ k then
      let w := packedEntry v (k-s)
      ⟨z.lo - (w.hi/p + 1), z.hi - w.lo/p⟩
    else ⟨0, z.hi⟩) 85

def packedArray (z : ℕ) : Array SieveEntry :=
  Array.ofFn fun (k : Fin 85) => packedEntry z k

private def nextEntry (z p k : ℕ) : SieveEntry :=
  let v := packedEntry z k
  let s := sieveShift p
  if s ≤ k then
    let child := packedEntry z (k-s)
    ⟨v.lo - (child.hi/p+1), v.hi - child.lo/p⟩
  else ⟨0, v.hi⟩

def checkTransition (a p b : ℕ) : Bool :=
  (List.range 85).all fun k => decide (nextEntry a p k = packedEntry b k)

def checkTrace (a b : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => a == b
  | p::ps, z::zs => checkTransition a p z && checkTrace z b ps zs
  | _, _ => false

private theorem ofFn_entry {m : ℕ} {α : Type} [Inhabited α] (f : Fin m → α)
    (k : ℕ) (hk : k < m) : (Array.ofFn f)[k]! = f ⟨k,hk⟩ := by
  have h : k < (Array.ofFn f).size := by simpa only [Array.size_ofFn] using hk
  exact (getElem!_pos (Array.ofFn f) k h).trans (Array.getElem_ofFn h)

private theorem array_entry (z k : ℕ) (hk : k < 85) : (packedArray z)[k]! = packedEntry z k :=
  ofFn_entry (fun (j : Fin 85) => packedEntry z j.val) k hk

private theorem transition_sound (a p b : ℕ) (h : checkTransition a p b) :
    sieveStep (packedArray a) p = packedArray b := by
  apply Array.ext (by simp [sieveStep, packedArray])
  intro k h₁ h₂
  have hk : k < 85 := by simpa [packedArray] using h₂
  have hh := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  simp only [decide_eq_true_eq] at hh
  simp only [sieveStep, packedArray, Array.getElem_ofFn]
  change sieveEntryStep (packedArray a) p k = packedEntry b k
  rw [← hh]
  unfold sieveEntryStep nextEntry
  dsimp only
  rw [array_entry a k hk, array_entry a (k - sieveShift p) (by omega)]

theorem trace_sound {a b : ℕ} (ps zs : List ℕ) (h : checkTrace a b ps zs) :
    ps.foldl sieveStep (packedArray a) = packedArray b := by
  induction ps generalizing a zs with
  | nil =>
    cases zs with
    | nil => simpa [checkTrace] using congrArg packedArray (beq_iff_eq.mp h)
    | cons => simp [checkTrace] at h
  | cons p ps ih =>
    cases zs with
    | nil => simp [checkTrace] at h
    | cons z zs =>
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      rw [List.foldl_cons, transition_sound _ _ _ h₁]
      exact ih zs h₂

theorem fold_of_trace (a b : ℕ) (ps zs : List ℕ) (v w : Array SieveEntry)
    (hv : v = packedArray a) (hh : checkTrace a b ps zs) (hw : packedArray b = w) :
    ps.foldl sieveStep v = w := by
  rw [hv, trace_sound ps zs hh, hw]

end LegendreP2.Proofs.H23
