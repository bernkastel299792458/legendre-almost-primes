import LegendreP2.Proofs.Q7.PairAbel
import LegendreP2.Proofs.Q7.PairPrice

/-! Q7 · the rational pair-fee checker of one q-block (small checker; data = a few rationals).

One block of an upper-group row (K1/S8, δ > 0) is an exponent range `[t, t1)` of exterior primes
`q`, together with the pair range `[a, cut)` of the marked primes `p` (`a = r.a`).  The checker
generates the uniform pair mesh `[a, k/pg, …, cut]` itself and prices every cell `[u, v)`:

* coefficient `coef` (an upper bound of the unpaid mark of `p ∈ [D^u, D^v)`):
    odd tree:  `wq v`;
    square:    `max 0 (wq v − (W − wq t1)·λ²)`, `λ = max 0 (1 − I_a·max_{ℓ∈{ℓlo,ℓhi}} ((rad−u)ℓ+1.48)/(gℓ+d))`;
* sieve price `price` (≥ `ℓ ×` the density of `q`-rough integers among the pq-quotients):
    radius exponent `r' = (1/(2τ) − t1 − v)/2` (so `D^{2r'}·q·p < n`), support cut `min(t, r')`,
    Gram floor `(g,d)` = full `(r', X)` if `r' ≤ t`, else Q5's restricted slab with the log witness
    from the tangent at an anchor `(r_a, λ_a)`;  `den = ⌊g + min(d/ℓlo, d/ℓhi)⌋`,
    `price = ⌈1/den + (1/4)·Ph/(4δ(1−δ)·den²·ℓlo)⌉`;
* step height `⌈coef·price⌉` (0 if `coef = 0`), knot error `knotTierError(lo·τ·u)`, log cap
  `knotLogUpper u v`; the block charge is `abelCharge (knotTierError(lo·τ·cut)) 0 steps`.
All roundings are to the grid 10⁻¹⁸ in the safe direction.  Soundness: `PairSound.lean`. -/

namespace LegendreP2.Proofs.Q7
open LegendreP2.Skeleton LegendreP2.Interval
open LegendreP2.Proofs.Q5.RestrictedCheck (FloorOK TierQ)

def rndUp (x : ℚ) : ℚ := ((⌈x * 10^18⌉ : ℤ) : ℚ) / 10^18
def rndDown (x : ℚ) : ℚ := ((⌊x * 10^18⌋ : ℤ) : ℚ) / 10^18

theorem le_rndUp (x : ℚ) : x ≤ rndUp x := by
  unfold rndUp
  rw [le_div_iff₀ (by norm_num)]
  exact Int.le_ceil _

theorem rndDown_le (x : ℚ) : rndDown x ≤ x := by
  unfold rndDown
  rw [div_le_iff₀ (by norm_num)]
  exact Int.floor_le _

/-- Constants of the pq sieve of one block (checked once per block). -/
structure PQData where
  t : ℚ
  t1 : ℚ
  I : ℚ
  E : ℚ
  rmin : ℚ
  X : ℚ
  eps : ℚ
  K : ℕ
  N0 : ℕ
  Ph : ℚ
  lp : ℕ
  anchors : List (ℚ × ℚ)
  deriving Repr

/-- Kind of the unpaid mark: odd tree (full weight) or primary square
(radius exponent `rad`, primary Gram floor `g·ℓ + d`, inflation `I` for `p ≥ D^a`). -/
inductive PairKind
  | odd
  | square (rad g d I : ℚ)
  deriving Repr

structure PairBlock where
  kind : PairKind
  pq : PQData
  cut : ℚ
  pg : ℕ
  claim : ℚ
  deriving Repr

def ellLo (r : BandRow) : ℚ := r.tau * r.lo

def rOf (r : BandRow) (B : PQData) (v : ℚ) : ℚ := (1/(2*r.tau) - B.t1 - v)/2

def pickAnchor : List (ℚ × ℚ) → ℚ → ℚ × ℚ → ℚ × ℚ
  | [], _, acc => acc
  | a :: as, rp, acc => pickAnchor as rp (if a.1 ≤ rp then a else acc)

def anchorOf (B : PQData) (rp : ℚ) : ℚ × ℚ := pickAnchor B.anchors rp (B.anchors.headD (1, 0))

/-- Gram floor `(g, d)` of the pair square: `G(D^{r'}, D^{min(t,r')}) ≥ g·ℓ + d`. -/
def cellGram (r : BandRow) (B : PQData) (rp : ℚ) : ℚ × ℚ :=
  if rp ≤ B.t then (rp, B.X) else
    let ra := (anchorOf B rp).1
    let la := (anchorOf B rp).2
    let L := la + (rp - ra)/ra
    let ε := B.E/(B.t*ellLo r)^3
    (rp - B.I*(rp*L - (rp - B.t) + (rp - B.t)*ε), B.X - B.I*(37/25)*(L + ε))

def cellDen (r : BandRow) (hiL : ℚ) (B : PQData) (v : ℚ) : ℚ :=
  let gd := cellGram r B (rOf r B v)
  rndDown (gd.1 + min (gd.2/ellLo r) (gd.2/(r.tau*hiL)))

def cellPrice (r : BandRow) (hiL : ℚ) (B : PQData) (v : ℚ) : ℚ :=
  let den := cellDen r hiL B v
  rndUp (1/den + (1/4)*B.Ph/(4*r.delta*(1-r.delta)*den^2*ellLo r))

def priceOK (r : BandRow) (hiL : ℚ) (B : PQData) (v : ℚ) : Bool :=
  decide (0 < rOf r B v ∧ B.rmin ≤ rOf r B v ∧ 0 < cellDen r hiL B v ∧
    rOf r B v * (r.tau*hiL) ≤ 9*(B.K+1))

def worstRatio (r : BandRow) (hiL rad g d u : ℚ) : ℚ :=
  max (((rad-u)*ellLo r + 37/25)/(g*ellLo r + d)) (((rad-u)*(r.tau*hiL) + 37/25)/(g*(r.tau*hiL) + d))

def cellCoef (r : BandRow) (hiL t1 : ℚ) (k : PairKind) (u v : ℚ) : ℚ :=
  match k with
  | .odd => wq r v
  | .square rad g d I =>
    let lam := max 0 (1 - I*worstRatio r hiL rad g d u)
    max 0 (wq r v - ((r.U - r.V) - wq r t1)*lam^2)

def cellHeight (r : BandRow) (hiL : ℚ) (B : PairBlock) (u v : ℚ) : ℚ :=
  let c := cellCoef r hiL B.pq.t1 B.kind u v
  if c = 0 then 0 else rndUp (c * cellPrice r hiL B.pq v)

def cellOK (r : BandRow) (hiL : ℚ) (B : PairBlock) (uv : ℚ × ℚ) : Bool :=
  cellCoef r hiL B.pq.t1 B.kind uv.1 uv.2 = 0 || priceOK r hiL B.pq uv.2

def meshPts (lo hi : ℚ) (pg : ℕ) : List ℚ :=
  lo :: ((List.range' (⌊lo*pg⌋₊ + 1) (⌈hi*pg⌉₊ - ⌊lo*pg⌋₊ - 1)).map (fun k => (k:ℚ)/pg) ++ [hi])

def cellsOf (pts : List ℚ) : List (ℚ × ℚ) := pts.zip pts.tail

def mkStep (r : BandRow) (hiL : ℚ) (B : PairBlock) (uv : ℚ × ℚ) : AbelStep :=
  ⟨uv.1, uv.2, cellHeight r hiL B uv.1 uv.2, G25.knotTierError (r.lo*r.tau*uv.1),
    G25.knotLogUpper uv.1 uv.2⟩

def PairBlock.cells (r : BandRow) (B : PairBlock) : List (ℚ × ℚ) := cellsOf (meshPts r.a B.cut B.pg)

def PairBlock.steps (r : BandRow) (hiL : ℚ) (B : PairBlock) : List AbelStep :=
  (B.cells r).map (mkStep r hiL B)

def PairBlock.charge (r : BandRow) (hiL : ℚ) (B : PairBlock) : ℚ :=
  abelCharge (G25.knotTierError (r.lo*r.tau*B.cut)) 0 (B.steps r hiL)

/-- Block-level checks of the pq-sieve constants. -/
def PQData.ok (r : BandRow) (hiL : ℚ) (B : PQData) : Bool :=
  decide (0 < B.t ∧ B.t < B.t1 ∧ TierQ (B.t*ellLo r) B.E ∧
    1 < (expPoint 16 (B.t*ellLo r)).lo ∧
    (expPoint 16 (B.t*ellLo r)).lo ≤ B.I*((expPoint 16 (B.t*ellLo r)).lo - 1) ∧
    FloorOK B.rmin (ellLo r) B.X B.eps ∧ 0 < B.rmin ∧
    1 ≤ B.N0 ∧ (B.N0:ℚ) ≤ (expPoint 16 (B.rmin*ellLo r)).lo ∧
    phaseConst B.K B.N0 ≤ B.Ph ∧ B.anchors ≠ []) &&
  B.anchors.all (fun a => decide (0 < a.1 ∧ a.1 ≤ B.t*(expPoint B.lp a.2).lo))

def PairKind.ok (r : BandRow) (hiL cut : ℚ) : PairKind → Bool
  | .odd => true
  | .square rad g d I => decide (cut ≤ rad ∧ 0 < g*ellLo r + d ∧ 0 < g*(r.tau*hiL) + d ∧
      1 < (expPoint 16 (r.a*ellLo r)).lo ∧
      (expPoint 16 (r.a*ellLo r)).lo ≤ I*((expPoint 16 (r.a*ellLo r)).lo - 1))

/-- The whole block check (decided by the kernel). -/
def PairBlock.check (r : BandRow) (hiL : ℚ) (B : PairBlock) : Bool :=
  decide (r.hi = some hiL ∧ 0 < r.a ∧ 0 < r.tau ∧ 0 < r.lo ∧ 7 ≤ r.lo*r.tau*B.cut ∧
      0 < r.delta ∧ r.delta ≤ 1/2 ∧ 1/3 ≤ r.U ∧ 0 ≤ r.curve ∧ r.V ≤ r.a ∧ r.V ≤ r.U) &&
    B.pq.ok r hiL && B.kind.ok r hiL B.cut &&
    stepsFit r.a (B.steps r hiL) B.cut && (B.steps r hiL).all (knotStep r) &&
    (B.cells r).all (cellOK r hiL B) && decide (B.charge r hiL ≤ B.claim)

end LegendreP2.Proofs.Q7
