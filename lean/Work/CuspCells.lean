import PowerPieces

namespace ClosedCusp
open Real Set
noncomputable section

theorem pow5 {x : ℝ} (hx : 0 < x) : x^(5/4:ℝ) = x^(1/4:ℝ)*x := by
  convert Real.rpow_add_one hx.ne' (1/4) using 2 <;> norm_num

theorem powm3 {x : ℝ} (hx : 0 < x) : x^(-(3/4):ℝ) = x^(1/4:ℝ)/x := by
  convert Real.rpow_sub_one hx.ne' (1/4) using 2 <;> norm_num

theorem powm7 {x : ℝ} (hx : 0 < x) : x^(-(7/4):ℝ) = x^(-(3/4):ℝ)/x := by
  convert Real.rpow_sub_one hx.ne' (-(3/4)) using 2 <;> norm_num

theorem powm11 {x : ℝ} (hx : 0 < x) : x^(-(11/4):ℝ) = x^(-(7/4):ℝ)/x := by
  convert Real.rpow_sub_one hx.ne' (-(7/4)) using 2 <;> norm_num

theorem lowMid {c : ℝ} (hc : 0 < c) :
    (midArc c).val c = (lowArc c).val c ∧
    (midArc c).d c ≤ (lowArc c).d c ∧
    (midArc c).budget c = (lowArc c).budget c := by
  have q := Real.rpow_pos_of_pos hc (1/4:ℝ)
  norm_num [midArc,lowArc,Arc.val,Arc.d,Arc.budget,Arc.F,Arc.H]
  rw [pow5 hc, powm7 hc, powm3 hc]
  constructor
  · ring
  constructor
  · field_simp <;> nlinarith
  · field_simp <;> ring

theorem midTail {c B : ℝ} (hb : 0 < B) :
    (tailArc c B).val B = (midArc c).val B ∧
    (tailArc c B).d B ≤ (midArc c).d B ∧
    (tailArc c B).budget B = (midArc c).budget B := by
  have q := Real.rpow_pos_of_pos hb (1/4:ℝ)
  norm_num [midArc,tailArc,Arc.val,Arc.d,Arc.budget,Arc.F,Arc.H]
  rw [powm11 hb, powm7 hb, powm3 hb]
  constructor
  · field_simp 
  constructor
  · field_simp <;> nlinarith
  · field_simp <;> ring

def selected (c B x : ℝ) : Arc :=
  if x ≤ B then (if x ≤ c then lowArc c else midArc c) else tailArc c B

def val (c B x : ℝ) := (selected c B x).val x
def budget (c B x : ℝ) := (selected c B x).budget x

theorem drops {c B j a b : ℝ} (hc : 0 < c) (cb : c ≤ B) (ha : 0 < a)
    (ja : j ≤ a) (ab : a ≤ b) (bj : b ≤ j+1) :
    (selected c B b).pot j b ≤ (selected c B a).pot j a := by
  have hb := hc.trans_le cb
  have arc0 {u v : ℝ} (au : a ≤ u) (uv : u ≤ v) (vb : v ≤ b) :
      (lowArc c).pot j v ≤ (lowArc c).pot j u := by
    apply Arc.decreases _ (ha.trans_le au) (ja.trans au) uv (vb.trans bj)
    · norm_num [lowArc]
    · simp [lowArc]
    · norm_num [lowArc]; first | positivity | nlinarith [inv_pos.mpr hc]
  have arc1 {u v : ℝ} (au : a ≤ u) (uv : u ≤ v) (vb : v ≤ b) :
      (midArc c).pot j v ≤ (midArc c).pot j u := by
    apply Arc.decreases _ (ha.trans_le au) (ja.trans au) uv (vb.trans bj) <;> norm_num [midArc]
  have arc2 {u v : ℝ} (au : a ≤ u) (uv : u ≤ v) (vb : v ≤ b) :
      (tailArc c B).pot j v ≤ (tailArc c B).pot j u := by
    apply Arc.decreases _ (ha.trans_le au) (ja.trans au) uv (vb.trans bj) <;> norm_num [tailArc] <;> linarith
  have merge0 {u v : ℝ} (au : a ≤ u) (uv : u ≤ v) (vb : v ≤ b) :
      (if v ≤ c then (lowArc c).pot j v else (midArc c).pot j v) ≤
      (if u ≤ c then (lowArc c).pot j u else (midArc c).pot j u) := by
    apply join uv
    · intro a' b' ua' hab b'v _
      exact arc0 (au.trans ua') hab (b'v.trans vb)
    · intro a' b' ua' hab b'v _
      exact arc1 (au.trans ua') hab (b'v.trans vb)
    · intro uc cv
      exact Arc.join_at (ja.trans (au.trans uc)) ((cv.trans vb).trans bj)
        (lowMid hc).1 (lowMid hc).2.1 (lowMid hc).2.2
  suffices goal : (if b ≤ B then (if b ≤ c then (lowArc c).pot j b else (midArc c).pot j b) else (tailArc c B).pot j b) ≤ (if a ≤ B then (if a ≤ c then (lowArc c).pot j a else (midArc c).pot j a) else (tailArc c B).pot j a) by
    unfold selected
    split_ifs at * <;> assumption
  apply join ab
  · intro u v au uv vb _
    exact merge0 au uv vb
  · intro u v au uv vb _
    exact arc2 au uv vb
  · intro aB Bb
    have h2 := Arc.join_at (ja.trans aB) (Bb.trans bj)
      (midTail (c:=c) hb).1 (midTail (c:=c) hb).2.1 (midTail (c:=c) hb).2.2
    by_cases h : B ≤ c
    · have e := le_antisymm h cb
      subst B
      simp
      exact h2.trans (Arc.join_at (ja.trans aB) (Bb.trans bj) (lowMid hc).1 (lowMid hc).2.1 (lowMid hc).2.2)
    · simpa [h] using h2

theorem cell {c B : ℝ} (hc : 0 < c) (cb : c ≤ B) {j : ℝ} (hj : 0 < j) :
    (val c B j + val c B (j+1))/2 ≤ budget c B (j+1) - budget c B j := by
  have h := drops hc cb hj (j:=j) le_rfl (show j ≤ j+1 by linarith) le_rfl
  simp [Arc.pot,potential,kernel] at h
  unfold val budget Arc.budget
  linarith

end
end ClosedCusp

