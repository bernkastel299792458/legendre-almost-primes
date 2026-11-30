import LegendreP2.Proofs.H23.SieveData
import LegendreP2.Proofs.G23.TightRootSieve
import LegendreP2.Proofs.G16.F2a
import LegendreP2.Proofs.G16.F2b

/-! S9 §4. A capacity-indexed finite Buchstab sieve. At level k the same two
integer prices bound the sifted mass for every d with 2^k d ≤ 32 H.
Splitting off p uses the previous prices at k and at k − ⌈log₂ p⌉.
All rounds of the lower and upper endpoints are outward. -/

namespace LegendreP2.Proofs.H23
open LegendreP2.Skeleton LegendreP2.Proofs.G23

private noncomputable def score (n : ℕ) (δ : ℝ) (ps : List ℕ) (d : ℕ) : ℝ :=
  (sieveScale:ℝ)*d/((1-δ)*(2*n)) * divSiftMass n δ ps d

def SieveBounds (ps : List ℕ) (v : Array SieveEntry) : Prop :=
  ∀ (n d k : ℕ) (δ : ℝ), 0 < n → 0 < d → 1/5 ≤ δ ∧ δ ≤ 1/2 → k < 85 →
    (2:ℝ)^k*d ≤ ((1-δ)*(2*n))*32 →
    ((v[k]!).lo:ℝ) ≤ score n δ ps d ∧ score n δ ps d ≤ ((v[k]!).hi:ℝ)

private theorem round_div (a b : ℕ) (hb : 0 < b) :
    ((a/b : ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b + 1 : ℕ):ℝ) := by
  have hpos : (0:ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor
  · exact_mod_cast Nat.div_mul_le_self a b
  · have h := Nat.lt_mul_div_succ a hb
    exact_mod_cast (show a ≤ (a/b+1)*b by simpa [Nat.mul_comm] using h.le)

private theorem sub_lower (a b : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h : (a:ℝ)-b ≤ x) :
    ((a-b : ℕ):ℝ) ≤ x := by
  by_cases hba : b ≤ a
  · rwa [Nat.cast_sub hba]
  · simpa only [Nat.sub_eq_zero_of_le (by omega : a ≤ b), Nat.cast_zero] using h0

private theorem sub_upper (a b : ℕ) {x : ℝ} (h : x ≤ (a:ℝ)-b) :
    x ≤ ((a-b : ℕ):ℝ) := by
  by_cases hba : b ≤ a
  · rwa [Nat.cast_sub hba]
  · have hab : (a:ℝ) ≤ b := by exact_mod_cast (show a ≤ b by omega)
    exact h.trans ((sub_nonpos.mpr hab).trans (Nat.cast_nonneg _))

private theorem score_nonneg (n d : ℕ) (δ : ℝ) (ps : List ℕ) (hδ : δ ≤ 1/2) :
    0 ≤ score n δ ps d := by
  have h : 0 ≤ 1-δ := by linarith
  exact mul_nonneg (div_nonneg (by positivity) (mul_nonneg h (by positivity)))
    (divSiftMass_nonneg ..)

theorem initial_bounds : SieveBounds [] sieveInit := by
  intro n d k δ hn hd hδ hk hcap
  have hk' : k < sieveInit.size := by simpa [sieveInit] using hk
  rw [getElem!_pos sieveInit k hk']
  simp only [sieveInit, Array.getElem_ofFn]
  let H : ℝ := (1-δ)*(2*n)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hδ₁ : 0 < 1-δ := by linarith only [hδ.2]
  have hH : 0 < H := mul_pos hδ₁ (by positivity)
  have hQ : (0:ℝ) < (sieveScale:ℝ)*d/H := by positivity
  set R : ℝ := 32/(2:ℝ)^k
  have hδp : 0 < δ := by linarith only [hδ.1]
  have h2n : (0:ℝ) < 2*n := by positivity
  have hpos2 : (0:ℝ) < 2^k := by positivity
  have hdh : (d:ℝ)/H ≤ R := by
    apply (div_le_div_iff₀ hH hpos2).mpr
    change (2:ℝ)^k*d ≤ H*32 at hcap
    linarith only [hcap]
  have hQsmall : (sieveScale:ℝ)*d/H ≤ sieveScale*R := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hdh (by positivity)
  have hfac : d/(4*δ*(2*(n:ℝ))) ≤ R := by
    apply le_trans _ hdh
    apply div_le_div_of_nonneg_left hd'.le hH
    dsimp [H]
    exact mul_le_mul_of_nonneg_right (by linarith only [hδ.1]) h2n.le
  let err := latticeError ((n:ℝ)^2) (2*n) d 0 δ
  have hle := G16.lattice_smooth ((n:ℝ)^2) (2*n) d 0 δ h2n hd' ⟨hδp,hδ.2⟩
  change |err| ≤ _ at hle
  have he1 : |err| ≤ 1 := hle.trans (min_le_left ..)
  have he2 : |err| ≤ R := (hle.trans (min_le_right ..)).trans hfac
  have mul1 : (sieveScale:ℝ)*d/H*|err| ≤ sieveScale*R := by
    calc
      _ ≤ (sieveScale:ℝ)*d/H*1 := mul_le_mul_of_nonneg_left he1 hQ.le
      _ ≤ _ := by simpa using hQsmall
  have mul2 := mul_le_mul hQsmall he2 (abs_nonneg err) (hQ.le.trans hQsmall)
  have upper1 := (round_div (sieveScale*32) (2^k) (by positivity)).2
  have upper2 := (round_div (sieveScale*1024) (2^(2*k)) (by positivity)).2
  push_cast at upper1 upper2
  have hfirst : (sieveScale:ℝ)*R = (sieveScale:ℝ)*32/2^k := by dsimp [R]; ring
  have hsecond : (sieveScale:ℝ)*R*R = (sieveScale:ℝ)*1024/2^(2*k) := by
    dsimp [R]
    rw [two_mul, pow_add]
    ring
  rw [hfirst] at mul1
  rw [hsecond] at mul2
  let e := min (sieveScale*32/2^k) (sieveScale*1024/2^(2*k)) + 1
  have hE : (sieveScale:ℝ)*d/H*|err| ≤ e := by
    simp only [e, Nat.cast_add, Nat.cast_one, Nat.cast_min, ← min_add_add_right]
    exact le_min (mul1.trans upper1) (mul2.trans upper2)
  have eqM : divSiftMass n δ [] d = H/d+err := by
    simpa [divSiftMass,divSiftOK,H,err,Nat.dvd_iff_mod_eq_zero] using
      G16.residue_mass n d 0 δ hn hd hd ⟨hδp.le,hδ.2⟩
  have heq : (sieveScale:ℝ)*d/H*(H/d) = sieveScale := by field_simp
  have eqscore : score n δ [] d = sieveScale + (sieveScale:ℝ)*d/H*err := by
    unfold score
    change (sieveScale:ℝ)*d/H*divSiftMass n δ [] d = _
    rw [eqM,mul_add,heq]
  rw [← abs_of_pos hQ, ← abs_mul] at hE
  have hpair := abs_le.mp hE
  change ((sieveScale-e:ℕ):ℝ) ≤ score n δ [] d ∧ score n δ [] d ≤ ((sieveScale+e:ℕ):ℝ)
  constructor
  · apply sub_lower _ _ (score_nonneg n d δ [] hδ.2)
    rw [eqscore]
    linarith only [hpair.1]
  · rw [eqscore,Nat.cast_add]
    linarith only [hpair.2]


private theorem score_split (n d p : ℕ) (δ : ℝ) (ps : List ℕ) (hd : 0 < d) (hp : 0 < p)
    (hc : ∀ q ∈ ps, Nat.Coprime q p) :
    score n δ (p::ps) d = score n δ ps d - score n δ ps (d*p)/p := by
  unfold score
  rw [divSiftMass_split n δ ps d p hd hp hc, Nat.cast_mul]
  have hp' : (p:ℝ) ≠ 0 := by positivity
  field_simp

private theorem get_ofFn {m : ℕ} {α : Type} [Inhabited α] (f : Fin m → α) (k : ℕ) (hk : k < m) :
    (Array.ofFn f)[k]! = f ⟨k,hk⟩ := by
  have h : k < (Array.ofFn f).size := by simpa only [Array.size_ofFn] using hk
  exact (getElem!_pos (Array.ofFn f) k h).trans (Array.getElem_ofFn h)

private theorem step_get (v : Array SieveEntry) (p k : ℕ) (hk : k < 85) :
    (sieveStep v p)[k]! = sieveEntryStep v p k :=
  get_ofFn (fun (j : Fin 85) => sieveEntryStep v p j.val) k hk

private theorem prime_le_shift (p : ℕ) (hp : 0 < p) : p ≤ 2^(sieveShift p) := by
  have h := Nat.lt_log2_self (n := p-1)
  change p ≤ 2^((p-1).log2+1)
  omega

private theorem next_capacity {H : ℝ} (d k p : ℕ) (hp : 0 < p)
    (hs : sieveShift p ≤ k) (hcap : (2:ℝ)^k*d ≤ H) :
    (2:ℝ)^(k-sieveShift p)*((d*p:ℕ):ℝ) ≤ H := by
  have hpow : (p:ℝ) ≤ (2:ℝ)^sieveShift p := by exact_mod_cast prime_le_shift p hp
  have he : (2:ℝ)^(k-sieveShift p) * (2:ℝ)^sieveShift p = (2:ℝ)^k := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  rw [Nat.cast_mul]
  calc
    _ ≤ 2^(k-sieveShift p) * ((d:ℝ)*2^(sieveShift p)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg d)) (by positivity)
    _ = (2^(k-sieveShift p) * 2^(sieveShift p))*(d:ℝ) := by ring
    _ ≤ H := by rw [he]; exact hcap

private theorem round_step {X Y : ℝ} (p : ℕ) (hp : 0 < p)
    (z w : SieveEntry) (base : (z.lo:ℝ) ≤ X ∧ X ≤ (z.hi:ℝ))
    (child : (w.lo:ℝ) ≤ Y ∧ Y ≤ (w.hi:ℝ)) (hnpos : 0 ≤ X - Y/p) :
    ((z.lo - (w.hi/p+1):ℕ):ℝ) ≤ X-Y/p ∧ X-Y/p ≤ ((z.hi - w.lo/p:ℕ):ℝ) := by
  have hp' := (Nat.cast_pos (α := ℝ)).mpr hp
  have small := ((round_div w.lo p hp).1).trans (div_le_div_of_nonneg_right child.1 hp'.le)
  have big := (div_le_div_of_nonneg_right child.2 hp'.le).trans (round_div w.hi p hp).2
  exact ⟨sub_lower _ _ hnpos (sub_le_sub base.1 big), sub_upper _ _ (sub_le_sub base.2 small)⟩

private theorem entry_bound {ps : List ℕ} {v : Array SieveEntry} (hv : SieveBounds ps v)
    (p : ℕ) (hp : p.Prime) (hc : ∀ q ∈ ps, Nat.Coprime q p)
    (n d k : ℕ) (δ : ℝ) (hn : 0 < n) (hd : 0 < d) (hδ : 1/5 ≤ δ ∧ δ ≤ 1/2)
    (hk : k < 85) (hcap : (2:ℝ)^k*d ≤ ((1-δ)*(2*n))*32) :
    ((sieveEntryStep v p k).lo:ℝ) ≤ score n δ (p::ps) d ∧
      score n δ (p::ps) d ≤ ((sieveEntryStep v p k).hi:ℝ) := by
  have base := hv n d k δ hn hd hδ hk hcap
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hnpos := score_nonneg n d δ (p::ps) hδ.2
  rw [score_split n d p δ ps hd hp.pos hc] at hnpos ⊢
  by_cases hs : sieveShift p ≤ k
  · have bounds := hv n (d*p) (k-sieveShift p) δ hn (Nat.mul_pos hd hp.pos) hδ
      (lt_of_le_of_lt (Nat.sub_le ..) hk) (next_capacity d k p hp.pos hs hcap)
    simpa only [sieveEntryStep, ite_eq_left hs] using
      round_step p hp.pos (v[k]!) (v[k-sieveShift p]!) base bounds hnpos
  · have h := score_nonneg n (d*p) δ ps hδ.2
    simp only [sieveEntryStep, ite_eq_right hs, Nat.cast_zero]
    exact ⟨hnpos, (sub_le_self _ (div_nonneg h hp'.le)).trans base.2⟩

theorem step_bounds {ps : List ℕ} {v : Array SieveEntry} (hv : SieveBounds ps v) (p : ℕ)
    (hp : p.Prime) (hc : ∀ q ∈ ps, Nat.Coprime q p) :
    SieveBounds (p::ps) (sieveStep v p) := by
  intro n d k δ hn hd hδ hk hcap
  rw [step_get v p k hk]
  exact entry_bound hv p hp hc n d k δ hn hd hδ hk hcap

theorem bounds_lower {ps : List ℕ} {v : Array SieveEntry} (hv : SieveBounds ps v)
    (n d k : ℕ) (δ : ℝ) (hn : 0 < n) (hd : 0 < d) (hδ : 1/5 ≤ δ ∧ δ ≤ 1/2)
    (hk : k < 85) (hcap : (2:ℝ)^k*d ≤ ((1-δ)*(2*n))*32) :
    ((1-δ)*(2*n)/(d:ℝ)) * (((v[k]!).lo:ℝ)/1000000000000) ≤ divSiftMass n δ ps d := by
  obtain ⟨h,_⟩ := hv n d k δ hn hd hδ hk hcap
  have hδ₁ : 0 < 1-δ := by linarith only [hδ.2]
  have hH : 0 < (1-δ)*(2*(n:ℝ)) := mul_pos hδ₁ (by positivity)
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  unfold score at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hH] at h
  norm_num [sieveScale] at h
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
  linarith only [h]

end LegendreP2.Proofs.H23
