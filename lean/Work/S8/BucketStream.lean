import S8.BucketRows

namespace ClosedCusp.BucketGram.Stream
set_option maxHeartbeats 0

/-- Compare a whole row, consuming the aligned inputs once from left to right. -/
def scan (p : ℕ) : List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → Bool
  | [], _, _, _, _ => true
  | b::bs, old, new, caps, vals =>
    decide (p*(caps.headD 0-1)<b ∧ new.headD 0 ≤ old.headD 0 + vals.headD 0/(p-1)) &&
      scan p bs old.tail new.tail caps.tail vals.tail

theorem scan_sound {p : ℕ} {bs old new caps vals : List ℕ} (ok : scan p bs old new caps vals=true)
    (i : ℕ) (hi : i<bs.length) :
    p*((caps[i]?.getD 0)-1) < bs[i]?.getD 0 ∧
      new[i]?.getD 0 ≤ old[i]?.getD 0 + vals[i]?.getD 0/(p-1) := by
  induction bs generalizing old new caps vals i with
  | nil => simp at hi
  | cons b bs ih =>
    simp only [scan,Bool.and_eq_true] at ok
    cases i with
    | zero =>
      simpa only [List.headD_eq_head?_getD,List.head?_eq_getElem?,List.getElem?_cons_zero,Option.getD_some]
        using of_decide_eq_true ok.1
    | succ i =>
      simpa only [List.getElem?_tail,List.getElem?_cons_succ] using
        ih ok.2 i (by simpa using hi)

theorem shifted (l : List ℕ) (i s : ℕ) :
    ((List.replicate s 0 ++ l)[i]?).getD 0 = previous l.toArray i s := by
  by_cases shorter : i < s
  · rw [List.getElem?_append_left (by simpa using shorter),List.getElem?_replicate_of_lt shorter]
    simp [previous, Nat.not_le.mpr shorter]
  · have longer : s ≤ i := by omega
    rw [List.getElem?_append_right (by simpa using longer)]
    simp [previous,longer,atNat]

theorem cert {bs old new : List ℕ} {p s : ℕ}
    (w : scan p bs old new (List.replicate s 0 ++ bs) (List.replicate s 0 ++ old)=true) :
    check bs.toArray old.toArray new.toArray p s=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have h := scan_sound w i (by simpa using List.mem_range.mp hi)
  rw [shifted,shifted] at h
  exact decide_eq_true (by simpa only [atNat,List.getElem?_toArray] using h)

#print axioms cert
end ClosedCusp.BucketGram.Stream
