import LegendreP2.Proofs.G23.TightRootSieve
import LegendreP2.Proofs.G16.F2a
import LegendreP2.Proofs.G16.F2b

/-! S9 §5. A finite upper sieve on actual quotient divisors. The
outward fixed-point split is adapted from H23.SieveCore. Capacities
use the finer rational base 17/16 and prime-specific checked shifts. -/
namespace LegendreP2.Proofs.H25.Prefix
open LegendreP2.Skeleton LegendreP2.Proofs.G23

structure DensityEntry where
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Inhabited, Repr

abbrev sieveScale : ℕ := 1000000000000

def initialEntry (k : ℕ) : DensityEntry :=
  let e := min (sieveScale*32*16^k / 17^k)
    (sieveScale*1024*16^(2*k) / 17^(2*k)) + 1
  ⟨sieveScale - e, sieveScale + e⟩

abbrev Entries := ℕ → DensityEntry

def sieveEntryStep (v : Entries) (p s k : ℕ) : DensityEntry :=
  let z := v k
  if s ≤ k then
    let w := v (k-s)
    ⟨z.lo - (w.hi/p + 1), z.hi - w.lo/p⟩
  else ⟨0, z.hi⟩

private noncomputable def score (n : ℕ) (δ : ℝ) (ps : List ℕ) (d : ℕ) : ℝ :=
  (sieveScale:ℝ)*d/((1-δ)*(2*n)) * divSiftMass n δ ps d

def SieveBounds (ps : List ℕ) (v : Entries) : Prop :=
  ∀ (n d k : ℕ) (δ : ℝ), 0 < n → 0 < d → 1/5 ≤ δ ∧ δ ≤ 1/2 → k < 512 →
    ((17/16):ℝ)^k*d ≤ ((1-δ)*(2*n))*32 →
    ((v k).lo:ℝ) ≤ score n δ ps d ∧ score n δ ps d ≤ ((v k).hi:ℝ)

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

theorem initial_bounds : SieveBounds [] initialEntry := by
  intro n d k δ hn hd hδ hk hcap
  let H : ℝ := (1-δ)*(2*n)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hδ₁ : 0 < 1-δ := by linarith only [hδ.2]
  have hH : 0 < H := mul_pos hδ₁ (by positivity)
  have hQ : (0:ℝ) < (sieveScale:ℝ)*d/H := by positivity
  set R : ℝ := 32/((17/16):ℝ)^k
  have hδp : 0 < δ := by linarith only [hδ.1]
  have h2n : (0:ℝ) < 2*n := by positivity
  have hpos2 : (0:ℝ) < ((17/16):ℝ)^k := by positivity
  have hdh : (d:ℝ)/H ≤ R := by
    apply (div_le_div_iff₀ hH hpos2).mpr
    change ((17/16):ℝ)^k*d ≤ H*32 at hcap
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
  have upper1 := (round_div (sieveScale*32*16^k) (17^k) (by positivity)).2
  have upper2 := (round_div (sieveScale*1024*16^(2*k)) (17^(2*k)) (by positivity)).2
  push_cast at upper1 upper2
  have hfirst : (sieveScale:ℝ)*R = (sieveScale:ℝ)*32*16^k/17^k := by
    dsimp [R]; rw [div_pow]; field_simp <;> ring
  have hsecond : (sieveScale:ℝ)*R*R = (sieveScale:ℝ)*1024*16^(2*k)/17^(2*k) := by
    dsimp [R]; rw [div_pow, two_mul, pow_add, pow_add]; field_simp <;> ring
  rw [hfirst] at mul1
  rw [hsecond] at mul2
  let e := min (sieveScale*32*16^k/17^k) (sieveScale*1024*16^(2*k)/17^(2*k)) + 1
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

private theorem next_capacity {H : ℝ} (d k p s : ℕ) (hshift : p*16^s ≤ 17^s)
    (hs : s ≤ k) (hcap : ((17/16):ℝ)^k*d ≤ H) :
    ((17/16):ℝ)^(k-s)*((d*p:ℕ):ℝ) ≤ H := by
  have hpow : (p:ℝ) ≤ ((17/16):ℝ)^s := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast hshift
  have he : ((17/16):ℝ)^(k-s) * ((17/16):ℝ)^s = ((17/16):ℝ)^k := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  rw [Nat.cast_mul]
  calc
    _ ≤ ((17/16):ℝ)^(k-s) * ((d:ℝ)*((17/16):ℝ)^s) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg d)) (by positivity)
    _ = (((17/16):ℝ)^(k-s) * ((17/16):ℝ)^s)*(d:ℝ) := by ring
    _ ≤ H := by rw [he]; exact hcap

private theorem round_step {X Y : ℝ} (p : ℕ) (hp : 0 < p)
    (z w : DensityEntry) (base : (z.lo:ℝ) ≤ X ∧ X ≤ (z.hi:ℝ))
    (child : (w.lo:ℝ) ≤ Y ∧ Y ≤ (w.hi:ℝ)) (hnpos : 0 ≤ X - Y/p) :
    ((z.lo - (w.hi/p+1):ℕ):ℝ) ≤ X-Y/p ∧ X-Y/p ≤ ((z.hi - w.lo/p:ℕ):ℝ) := by
  have hp' := (Nat.cast_pos (α := ℝ)).mpr hp
  have small := ((round_div w.lo p hp).1).trans (div_le_div_of_nonneg_right child.1 hp'.le)
  have big := (div_le_div_of_nonneg_right child.2 hp'.le).trans (round_div w.hi p hp).2
  exact ⟨sub_lower _ _ hnpos (sub_le_sub base.1 big), sub_upper _ _ (sub_le_sub base.2 small)⟩

private theorem entry_bound {ps : List ℕ} {v : Entries} (hv : SieveBounds ps v)
    (p s : ℕ) (hshift : p*16^s ≤ 17^s) (hp : p.Prime) (hc : ∀ q ∈ ps, Nat.Coprime q p)
    (n d k : ℕ) (δ : ℝ) (hn : 0 < n) (hd : 0 < d) (hδ : 1/5 ≤ δ ∧ δ ≤ 1/2)
    (hk : k < 512) (hcap : ((17/16):ℝ)^k*d ≤ ((1-δ)*(2*n))*32) :
    ((sieveEntryStep v p s k).lo:ℝ) ≤ score n δ (p::ps) d ∧
      score n δ (p::ps) d ≤ ((sieveEntryStep v p s k).hi:ℝ) := by
  have base := hv n d k δ hn hd hδ hk hcap
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hnpos := score_nonneg n d δ (p::ps) hδ.2
  rw [score_split n d p δ ps hd hp.pos hc] at hnpos ⊢
  by_cases hs : s ≤ k
  · have bounds := hv n (d*p) (k-s) δ hn (Nat.mul_pos hd hp.pos) hδ
      (lt_of_le_of_lt (Nat.sub_le ..) hk) (next_capacity d k p s hshift hs hcap)
    simpa only [sieveEntryStep, ite_eq_left hs] using
      round_step p hp.pos (v k) (v (k-s)) base bounds hnpos
  · have h := score_nonneg n (d*p) δ ps hδ.2
    simp only [sieveEntryStep, ite_eq_right hs, Nat.cast_zero]
    exact ⟨hnpos, (sub_le_self _ (div_nonneg h hp'.le)).trans base.2⟩

theorem step_bounds {ps : List ℕ} {v : Entries} (hv : SieveBounds ps v) (p s : ℕ) (hshift : p*16^s ≤ 17^s)
    (hp : p.Prime) (hc : ∀ q ∈ ps, Nat.Coprime q p) :
    SieveBounds (p::ps) (sieveEntryStep v p s) := by
  intro n d k δ hn hd hδ hk hcap
  exact entry_bound hv p s hshift hp hc n d k δ hn hd hδ hk hcap

structure DensityTable where
  primes : List ℕ
  limit : ℕ
  entries : Entries
  sound : SieveBounds primes entries
  factors : ∀ p ∈ primes, p.Prime ∧ p ≤ limit

def emptyTable : DensityTable := ⟨[],0,initialEntry,initial_bounds,by simp⟩

def updateCheck (v w : Entries) (p s : ℕ) : Bool :=
  (List.range 512).all fun k => decide (sieveEntryStep v p s k = w k)

def extendTable (v : DensityTable) (p s : ℕ) (w : Entries)
    (hp : p.Prime) (hinc : v.limit < p) (hshift : p*16^s ≤ 17^s)
    (hw : updateCheck v.entries w p s = true) : DensityTable where
  primes := p :: v.primes
  limit := p
  entries := w
  sound := by
    intro n d k δ hn hd hδ hk hcap
    have h := of_decide_eq_true (List.all_eq_true.mp hw k (List.mem_range.mpr hk))
    rw [← h]
    exact step_bounds v.sound p s hshift hp (fun q hq =>
      (Nat.coprime_primes (v.factors q hq).1 hp).mpr ((v.factors q hq).2.trans_lt hinc).ne)
      n d k δ hn hd hδ hk hcap
  factors q hq := by
    rcases List.mem_cons.mp hq with rfl | ht
    · exact ⟨hp,le_rfl⟩
    · exact ⟨(v.factors q ht).1,(v.factors q ht).2.trans hinc.le⟩

/-- Upper side of the normalized prefix table at the actual quotient. -/
theorem prefixMassUpper (v : DensityTable)
    (n q k : ℕ) (δ : ℝ) (hn : 0 < n) (hq : 0 < q) (hd : 1/5 ≤ δ ∧ δ ≤ 1/2)
    (hk : k < 512) (cap : ((17/16):ℝ)^k*q ≤ ((1-δ)*(2*n))*32) :
    divSiftMass n δ v.primes q ≤ ((1-δ)*(2*n)/q)*((v.entries k).hi:ℝ)/sieveScale := by
  have h := (v.sound n q k δ hn hq hd hk cap).2
  have hpos : 0 < (1-δ)*(2*(n:ℝ)) := mul_pos (by linarith only [hd.2]) (by positivity)
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  unfold score at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos] at h
  apply (le_div_iff₀ (by norm_num [sieveScale] : 0 < (sieveScale:ℝ))).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hq').mpr
  linarith only [h]

end LegendreP2.Proofs.H25.Prefix
