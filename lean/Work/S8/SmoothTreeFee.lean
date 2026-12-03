import S8.SmoothRates

namespace LegendreP2.Proofs.S8SmoothMoments
open Real Q6 G28
noncomputable section

def Rates.total (p : Rates) (U V l s : ℝ) :=
  p.flat*((2+log (4*l/s))/π) + p.inverse*(3/π) +
  p.cusp*((U*V/(π*s))^(1/4:ℝ)/((1/4:ℝ)*(1-1/4))/π)

theorem rates_sum (p : Rates) (U V l s : ℝ) (u0 : 0<U) (v0 : 0<V)
    (l0 : 0<l) (s0 : 0<s) (o : s≤4*l)
    (pc : 0≤p.flat) (pn : 0≤p.inverse) (ph : 0≤p.cusp)
    (f : ℕ → ℝ) (fs : Summable f)
    (bound : ∀ i : ℕ, f i ≤
      (p.flat + p.inverse*((i+1:ℕ):ℝ)^(-1/2:ℝ) + p.cusp*((i+1:ℕ):ℝ)^(1/4:ℝ))*weight U V l s i) :
    ∑' i, f i ≤ p.total U V l s := by
  let w := weight U V l s
  let m (i : ℕ) := ((i+1:ℕ):ℝ)^(-1/2:ℝ)*w i
  let h (i : ℕ) := ((i+1:ℕ):ℝ)^(1/4:ℝ)*w i
  have ws : Summable w := by simpa [w] using weight_summable U V l s 0 u0 v0 l0.le s0 (by norm_num)
  have ms : Summable m := weight_summable U V l s _ u0 v0 l0.le s0 (by norm_num)
  have hs : Summable h := weight_summable U V l s _ u0 v0 l0.le s0 (by norm_num)
  have fees (i : ℕ) : f i ≤ p.flat*w i + p.inverse*m i + p.cusp*h i := by
    apply (bound i).trans_eq
    dsimp [w,m,h]
    ring
  apply (fs.tsum_le_tsum fees (((ws.mul_left p.flat).add (ms.mul_left p.inverse)).add (hs.mul_left p.cusp))).trans
  rw [((ws.mul_left p.flat).add (ms.mul_left p.inverse)).tsum_add (hs.mul_left p.cusp),
    (ws.mul_left p.flat).tsum_add (ms.mul_left p.inverse),tsum_mul_left,tsum_mul_left,tsum_mul_left]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (smooth_mass U V l s u0 v0 l0 s0 o) pc)
    (mul_le_mul_of_nonneg_left (inverse_mass U V l s u0 v0 l0.le s0) pn))
    (mul_le_mul_of_nonneg_left (smooth_cusp U V l s (1/4) u0 v0 l0.le s0 (by norm_num) (by norm_num)) ph)

def Rates.scale (α : ℝ) (p : Rates) : Rates := ⟨α*p.flat, α*p.inverse, α*p.cusp⟩

def treeRates (outer : Bool) (U V d L α X H K : ℝ) : Rates :=
  Rates.scale α (if outer then oddRates U V d (33/128) (33/128) L X H K
    else oddRates V U (33/128) d (33/128) L X H K)

theorem tree_rates (outer : Bool) (U V d L α X H K k : ℝ) (u0 : 0<U) (v0 : 0<V)
    (dp : 0≤d) (ap : 0≤α) (xp : 0<X) (hp : 0≤H) (k0 : 0<K) (kp : 0<k) :
    let r := treeRates outer U V d L α X H K
    treeFee outer U V d L X H α k ≤ r.flat + r.inverse*k^(-1/2:ℝ) + r.cusp*k^(1/4:ℝ) := by
  cases outer
  · have h := mul_le_mul_of_nonneg_left (odd_rates V U (33/128) d (33/128) L X H K k v0 u0 (by norm_num) dp xp hp k0 kp) ap
    apply h.trans_eq
    simp only [treeRates,Rates.scale,Bool.false_eq_true,ite_false]
    ring
  · have h := mul_le_mul_of_nonneg_left (odd_rates U V d (33/128) (33/128) L X H K k u0 v0 dp (by norm_num) xp hp k0 kp) ap
    apply h.trans_eq
    simp only [treeRates,Rates.scale,ite_true]
    ring

theorem tree_nonneg (outer : Bool) (U V d L α X H K : ℝ) (u0 : 0<U) (v0 : 0<V)
    (dp : 0≤d) (ap : 0≤α) (xp : 0<X) (hp : 0≤H) (k0 : 0<K) :
    let r := treeRates outer U V d L α X H K
    0≤r.flat ∧ 0≤r.inverse ∧ 0≤r.cusp := by
  cases outer <;> dsimp [treeRates,Rates.scale,oddRates,logQuarter]
    <;> constructor <;> first | positivity | constructor <;> positivity

/-- A closed, three-term expression pays the true infinite Fourier series on this odd box. -/
theorem tree_box (outer : Bool) (U V d L α δ K : ℝ) (n : ℕ)
    (u0 : 0<U) (v0 : 0<V) (dp : 0≤d) (lp : 0≤L) (ap : 0≤α)
    (δ0 : 0<δ) (δh : δ≤1/2) (k0 : 0<K) (np : 0<n) :
    ∑' i : ℕ, treeSmoothTerm outer U V d L α δ n i ≤
      (treeRates outer U V d L α ((n:ℝ)^2/2) n K).total U V ((1-δ)*n) (δ*n) := by
  have n0 : 0<(n:ℝ) := by exact_mod_cast np
  have x0 : 0<(n:ℝ)^2/2 := by positivity
  have l0 : 0<1-δ := by linarith
  obtain ⟨f,m,c⟩ := tree_nonneg outer U V d L α _ n K u0 v0 dp ap x0 n0.le k0
  apply rates_sum _ U V _ _ u0 v0 (mul_pos l0 n0) (mul_pos δ0 n0) _ f m c _
    (treeSmoothTerm_summable outer U V d L α δ n u0 v0 dp lp ap δ0 (by linarith) np)
  · intro i
    have h := tree_rates outer U V d L α _ n K ((i+1:ℕ):ℝ) u0 v0 dp ap x0 n0.le k0 (by positivity)
    unfold treeSmoothTerm
    rw [← Nat.cast_succ i]
    exact mul_le_mul_of_nonneg_right h (smoothRate_nonneg _ _ _ _ _ _ _ (by positivity) (by positivity)
      (mul_nonneg l0.le n0.le) (mul_nonneg δ0.le n0.le))
  · nlinarith only [mul_le_mul_of_nonneg_right δh n0.le,n0.le]

#print axioms rates_sum
#print axioms tree_box
end
end LegendreP2.Proofs.S8SmoothMoments
