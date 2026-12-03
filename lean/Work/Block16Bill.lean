import Block16Flat

namespace ClosedCusp.Block16
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs Real Finset
noncomputable section

/-- Every remaining scalar series is priced for the actual smoothed box.
Only the uniform exponential-sum majorant is an input. -/
theorem all_frequency_bound (n g e i j : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n))
    (hg : 0 < g) (he : 0 < e) (D E A : ℝ) (hD : 0 ≤ D) (hE : 0 ≤ E) (hA : 0 ≤ A)
    (freq : FrequencyMajorant (box n g e i j hg he).left (box n g e i j hg he).right
      (fun u => |leftWeight n g e u|) (fun v => |rightWeight n g e v|)
      ((n:ℝ)^2/(g*e^2:ℝ)) ((2*n)/(g*e^2:ℝ))
      (fun k => (D+E*(k:ℝ)^(-(1/2):ℝ))+A*(k:ℝ)^(1/4:ℝ))) :
    |localError n g e i j hg he| ≤ 2*((D+E)*(1261/1000) +
      A*((21743/10000:ℝ)*(g:ℝ)^(-(1/4):ℝ)*discount i*discount j)) := by
  let p := ordinary n g e i j hg he
  let w := fun k : ℕ => D+E*(k:ℝ)^(-(1/2):ℝ)
  have paid := flat_and_decaying n g e i j hn onRow hg he
  have d := paid.1.1.mul_left D
  have ee := paid.2.1.mul_left E
  have equal (k : ℕ) : w (k+1)*p k = D*p k+E*(((k:ℝ)+1)^(-(1/2):ℝ)*p k) := by
    dsimp only [w]; push_cast; ring
  have sum : Summable (fun k => w (k+1)*p k) := by
    simp_rw [equal]; exact d.add ee
  have h := local_error_bound n g e i j hn onRow hg he w A hA freq sum
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add_left
  change (∑' k : ℕ, w (k+1)*p k) ≤ (D+E)*(1261/1000)
  simp_rw [equal]
  rw [Summable.tsum_add d ee, tsum_mul_left, tsum_mul_left, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left paid.1.2 hD) (mul_le_mul_of_nonneg_left paid.2.2 hE)

#print axioms all_frequency_bound
end
end ClosedCusp.Block16
