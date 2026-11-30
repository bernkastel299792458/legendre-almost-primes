import LegendreP2.Skeleton.Wheel

/-! S9 §5 / S8 FINITE8. Exact translated wheel counts at modulus 210.
The prefix recurrence and every maximum over the 210 possible starts are
checked once. For an actual (unbounded) start we reduce modulo the wheel. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton Finset

-- Each digit is the prefix count strictly below its index.
private def tally (k : ℕ) : ℕ :=
  (1339129719901185752397599855729679462743237197112874556639998093052138298541569464658707220701891163995794935614297893524280989230242136395211445003507012704048891864800391102695841780103546705572176354088116752679279700546873471165721562688540033675504690384915173812656326833738497813245438569739194262872517634399522714220311340388839730974856427411111106022096174908833188658180437887916407797035693472298176956212863397706677431193618733216832748393037001972501392708820786886893839476341401442486326730697714966659038995704456391883501813384084088490340997278894470330227470948061188836085652395400702091193899423648889494921218739720770465554167399468743146477974410125261795160497310491150599493307397586944 >>> (7*k)) % 128

def profileCap (b : ℕ) : ℕ :=
  (48891613286181174218360281239642112134349479354480241095951769583547178146285176221888858547328711461552630970601058121782698851932066247839529978078208931426288557308047207425949156886578507921307129077812557607137295950505293910080 >>> (6*b)) % 64

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

private theorem tally_step : ∀ k : Fin 338,
    tally (k.val+1) = tally k.val + if k.val.Coprime 210 then 1 else 0 := by
  decide +kernel

private theorem tally_bound : ∀ s : Fin 210, ∀ b : Fin 129,
    tally (s.val+b.val) ≤ tally s.val + profileCap b.val := by
  have h : (List.range 210).all (fun s => (List.range 129).all (fun b =>
      decide (tally (s+b) ≤ tally s + profileCap b))) = true := by decide +kernel
  intro s b
  have row := List.all_eq_true.mp h s.val (List.mem_range.mpr s.isLt)
  exact of_decide_eq_true (List.all_eq_true.mp row b.val (List.mem_range.mpr b.isLt))

private theorem translated_tally {s : ℕ} (hs : s < 210) (b : ℕ) (hb : b ≤ 128) :
    tally s + wheelCount 210 s b = tally (s+b) := by
  induction b with
  | zero => simp [wheelCount]
  | succ b ih =>
    have prev := ih (by omega)
    have next := tally_step ⟨s+b,by omega⟩
    change tally (s+b+1) = tally (s+b) + (if (s+b).Coprime 210 then 1 else 0) at next
    have more : wheelCount 210 s (b+1) =
        wheelCount 210 s b + if (s+b).Coprime 210 then 1 else 0 := by
      unfold wheelCount
      simpa only [Finset.sum_boole, Nat.cast_id] using
        (Finset.sum_range_succ (fun j => if (s+j).Coprime 210 then (1 : ℕ) else 0) b)
    rw [more, ← Nat.add_assoc, prev, ← next, Nat.add_assoc]

theorem profileCap_sound (s b : ℕ) (hb : b ≤ 128) : wheelCount 210 s b ≤ profileCap b := by
  have hs : s%210 < 210 := Nat.mod_lt _ (by decide)
  have hper (j : ℕ) : (s+j).Coprime 210 ↔ (s%210+j).Coprime 210 := by
    conv_lhs => rw [show s+j = (s%210+j) + 210*(s/210) by omega]
    exact Nat.coprime_add_mul_left_left _ _ _
  simp only [wheelCount, hper]
  have h1 := translated_tally hs b hb
  have h2 := tally_bound ⟨s%210,hs⟩ ⟨b,by omega⟩
  change wheelCount 210 (s%210) b ≤ profileCap b
  change tally (s%210+b) ≤ tally (s%210) + profileCap b at h2
  omega

end LegendreP2.Proofs.G25
