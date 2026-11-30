# H25 公开定理签名

以下 194 个声明与 `verify_h25.public_roots()` 的名称和模块逐项一致。类型保留源文件使用的记号及命名空间。

### `LegendreP2.Proofs.H25.checkedLowOuterReceipts`

命名空间 `LegendreP2.Proofs.H25`。[CheckedRows.lean 第 56 行](CheckedRows.lean#L56)

```lean
theorem checkedLowOuterReceipts
    (rest : ∀ i j, j < (packedRow i).codes.length → j ∉ (checkedRows i).indices → PaidIndex i j) :
    type_of% LegendreP2.Skeleton.lowOuterReceipts
```

### `LegendreP2.Proofs.H25.rationalFourier_paid`

命名空间 `LegendreP2.Proofs.H25`。[FourierPrice.lean 第 54 行](FourierPrice.lean#L54)

```lean
theorem rationalFourier_paid (r : BandRow) (n : ℕ) (o : OuterBlock) (model : OuterKernel)
    (K : ℕ) (P : ℚ) (hP : 0 ≤ P) (ok : (rationalFourierBudget K P).check model o = true)
    (box : FourierBox) (a b : ℕ → ℂ) (X W θ : ℝ) (hW : 0 ≤ W)
    (coeff : (∑ u ∈ box.left, ‖a u‖)*(∑ v ∈ box.right, ‖b v‖) ≤ r.unitMass n * (P:ℝ))
    (signed : (∑ q ∈ (LegendreInputs.primesLT (r.cut n o.hi)).filter
      (fun q : ℕ => r.cut n o.lo ≤ (q:ℝ)), model.remainderAt r n q) ≤
      ‖sawSum box.left box.right a b X θ - sawSum box.left box.right a b (X+W) θ‖)
    (base : 1 < (r.kernel n).D) (mass : 0 ≤ r.unitMass n)
    (fine : ∀ e ∈ o.steps, model.paysStep r n e) : o.Sound r n
```

### `LegendreP2.Proofs.H25.verifiedDegree`

命名空间 `LegendreP2.Proofs.H25`。[Geometry.lean 第 9 行](Geometry.lean#L9)

```lean
theorem verifiedDegree (r : BandRow) (terms : ℕ) (h : r.DegreeTest terms) : r.DegreeOK
```

### `LegendreP2.Proofs.H25.hybridCover`

命名空间 `LegendreP2.Proofs.H25`。[HybridColumns.lean 第 28 行](HybridColumns.lean#L28)

```lean
theorem hybridCover (i : Fin 7) (n : ℕ) (hc : (hybridRow i).band.Contains (logX n)) :
    ∃ j : Fin (hybridCount i), HybridWindow i j n
```

### `LegendreP2.Proofs.H25.hybridLowGrant`

命名空间 `LegendreP2.Proofs.H25`。[HybridColumns.lean 第 57 行](HybridColumns.lean#L57)

```lean
theorem hybridLowGrant
    (root : ∀ i j, HybridCellBound i j .root)
    (marked : ∀ i j, HybridCellBound i j .marked)
    (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (smooth : type_of% lattice_smooth) (s : LowRow) (hs : s ∈ lowRows)
    (hf : s.method = .hybrid) (n : ℕ) (hn : 1 ≤ n) (hc : s.band.Contains (logX n)) :
    s.band.unitMass n * s.band.grant ≤
      positiveTotal n s.band.delta (s.band.kernel n) - badTotal n s.band.delta (s.band.kernel n)
```

### `LegendreP2.Proofs.H25.lowOuterReceipts`

命名空间 `LegendreP2.Proofs.H25`。[Join.lean 第 9 行](Join.lean#L9)

```lean
theorem lowOuterReceipts (registered : Fin 38 → ℕ → Prop)
    (closed : ∀ i j, registered i j → PaidIndex i j)
    (rest : ∀ i j, j < (packedRow i).codes.length → ¬ registered i j → PaidIndex i j)
    (pe : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (wheel : type_of% wheelCap_sound) (s : LowRow) (hs : s ∈ lowRows) :
    ∃ p : NegativeReceipt, p.check s.band = true ∧
      ∀ n : ℕ, 1 ≤ n → s.band.Contains (logX n) →
        p.Knots s.band n ∧ ∀ b ∈ p.blocks,
          (b.method = .wheel ∨ b.method = .phaseSquare) ∧ b.oscillation = 0 ∧
          stepsFit b.lo b.steps b.hi = true ∧ ∀ e ∈ b.steps, singletonPaid s.band n e
```

### `LegendreP2.Proofs.H25.wideTest_wheel`

命名空间 `LegendreP2.Proofs.H25`。[LargeWheel.lean 第 52 行](LargeWheel.lean#L52)

```lean
theorem wideTest_wheel (m : CertifiedWheel) {r : BandRow} {hi : ℚ} {e : AbelStep}
    (hhi : r.hi = some hi) (test : wideTest m r hi e = true) : WheelCountJob r e
```

### `LegendreP2.Proofs.H25.largeAt_sound`

命名空间 `LegendreP2.Proofs.H25`。[LargeWheel.lean 第 127 行](LargeWheel.lean#L127)

```lean
theorem largeAt_sound (i : Fin 38) (j : ℕ) (ok : largeAt i j = true) :
    ∃ c, (packedRow i).codes[j]? = some c ∧ ∀ n : ℕ, 1 ≤ n →
      (frozenRow i).band.Contains (logX n) → singletonPaid (frozenRow i).band n (rowStep i c)
```

### `LegendreP2.Proofs.H25.withLP38_count`

命名空间 `LegendreP2.Proofs.H25`。[LPJoined38.lean 第 14 行](LPJoined38.lean#L14)

```lean
theorem withLP38_count (counts : LPCounts lpTable38) : (withLP38 counts).indices.card = 258
```

### `LegendreP2.Proofs.H25.receipt38_withLP`

命名空间 `LegendreP2.Proofs.H25`。[LPJoined38.lean 第 18 行](LPJoined38.lean#L18)

```lean
theorem receipt38_withLP (pe : LegendreInputs.PrimeEstimates) (counts : LPCounts lpTable38)
    (rest : ∀ j, j < (packedRow 37).codes.length → j ∉ (withLP38 counts).indices → PaidIndex 37 j) :
    FrozenRowReceipt 37
```

### `LegendreP2.Proofs.H25.LPWidthJob.wheel`

命名空间 `LegendreP2.Proofs.H25`。[LPWidths.lean 第 60 行](LPWidths.lean#L60)

```lean
theorem LPWidthJob.wheel (w : LPWidthJob) {table : List (ℕ × ℕ)} (counts : LPCounts table)
    {r : BandRow} {hi : ℚ} {e : AbelStep} (hh : r.hi = some hi)
    (ok : w.check table r hi e = true) : WheelCountJob r e
```

### `LegendreP2.Proofs.H25.LPWidthJob.paid`

命名空间 `LegendreP2.Proofs.H25`。[LPWidths.lean 第 120 行](LPWidths.lean#L120)

```lean
theorem LPWidthJob.paid (w : LPWidthJob) {table : List (ℕ × ℕ)} (counts : LPCounts table)
    (i : Fin 38) (ok : w.atIndex table i = true) : PaidIndex i w.index
```

### `LegendreP2.Proofs.H25.lpWidths38Checked`

命名空间 `LegendreP2.Proofs.H25`。[LPWidthsRow38.lean 第 95 行](LPWidthsRow38.lean#L95)

```lean
theorem lpWidths38Checked : lpJobs38.all (fun w => w.atIndex lpTable38 37) = true
```

### `LegendreP2.Proofs.H25.lpWidths38Paid`

命名空间 `LegendreP2.Proofs.H25`。[LPWidthsRow38.lean 第 98 行](LPWidthsRow38.lean#L98)

```lean
theorem lpWidths38Paid (counts : LPCounts lpTable38) (j : ℕ)
    (hj : j ∈ lpJobs38.map LPWidthJob.index) : PaidIndex 37 j
```

### `LegendreP2.Proofs.H25.PaymentTree.sound`

命名空间 `LegendreP2.Proofs.H25`。[Payment.lean 第 31 行](Payment.lean#L31)

```lean
theorem PaymentTree.sound (t : PaymentTree) {r : BandRow} {b : ℚ} {e : AbelStep}
    (hb : r.hi = some b) (ok : t.check r b e = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) : singletonPaid r n e
```

### `LegendreP2.Proofs.H25.indexedPayment_sound`

命名空间 `LegendreP2.Proofs.H25`。[Payment.lean 第 63 行](Payment.lean#L63)

```lean
theorem indexedPayment_sound (i : Fin 38) (j : ℕ) (t : PaymentTree)
    (ok : indexedPayment i j t = true) :
    ∃ c, (packedRow i).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow i).band.Contains (logX n) →
        singletonPaid (frozenRow i).band n (rowStep i c)
```

### `LegendreP2.Proofs.H25.pointwiseBlockCheck_sound`

命名空间 `LegendreP2.Proofs.H25`。[PaymentBlock.lean 第 40 行](PaymentBlock.lean#L40)

```lean
theorem pointwiseBlockCheck_sound {r : BandRow} {b : ℚ} {o : OuterBlock}
    {ts : List PaymentTree} (hb : r.hi = some b) (ok : pointwiseBlockCheck r b o ts = true)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) (base : 1 < (r.kernel n).D)
    (mass : 0 ≤ r.unitMass n) : o.Sound r n
```

### `LegendreP2.Proofs.H25.indexedPayment_block_sound`

命名空间 `LegendreP2.Proofs.H25`。[PaymentBlock.lean 第 51 行](PaymentBlock.lean#L51)

```lean
theorem indexedPayment_block_sound (i : Fin 38) (j : ℕ) (t : PaymentTree)
    (ok : indexedPayment i j t = true) :
    ∃ c, (packedRow i).codes[j]? = some c ∧
      let r := (frozenRow i).band
      let o := blockOfCode r (packedRow i).grid c
      o ∈ (frozenReceipt i).blocks ∧
        ∀ n : ℕ, 1 ≤ n → r.Contains (logX n) → o.Sound r n
```

### `LegendreP2.Proofs.H25.HardBlockBudget.sound`

命名空间 `LegendreP2.Proofs.H25`。[PaymentBlock.lean 第 114 行](PaymentBlock.lean#L114)

```lean
theorem HardBlockBudget.sound {r : BandRow} {n : ℕ} {o : OuterBlock} {model : OuterKernel}
    {p : HardBlockBudget} (ok : p.check model o = true) (w : HardBlockRealization r n o model p)
    (base : 1 < (r.kernel n).D) (mass : 0 ≤ r.unitMass n)
    (fine : ∀ e ∈ o.steps, model.paysStep r n e) : o.Sound r n
```

### `LegendreP2.Proofs.H25.paymentChecked32`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow32.lean 第 24 行](PaymentRow32.lean#L24)

```lean
theorem paymentChecked32 :
    paymentTrees32.all (fun p => indexedPayment 31 p.1 p.2) = true
```

### `LegendreP2.Proofs.H25.paymentPaid32`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow32.lean 第 28 行](PaymentRow32.lean#L28)

```lean
theorem paymentPaid32 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ paymentTrees32) :
    ∃ c, (packedRow 31).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 31).band.Contains (logX n) →
        singletonPaid (frozenRow 31).band n (rowStep 31 c)
```

### `LegendreP2.Proofs.H25.paymentChecked33`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow33.lean 第 23 行](PaymentRow33.lean#L23)

```lean
theorem paymentChecked33 :
    paymentTrees33.all (fun p => indexedPayment 32 p.1 p.2) = true
```

### `LegendreP2.Proofs.H25.paymentPaid33`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow33.lean 第 27 行](PaymentRow33.lean#L27)

```lean
theorem paymentPaid33 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ paymentTrees33) :
    ∃ c, (packedRow 32).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 32).band.Contains (logX n) →
        singletonPaid (frozenRow 32).band n (rowStep 32 c)
```

### `LegendreP2.Proofs.H25.paymentChecked34`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow34.lean 第 23 行](PaymentRow34.lean#L23)

```lean
theorem paymentChecked34 :
    paymentTrees34.all (fun p => indexedPayment 33 p.1 p.2) = true
```

### `LegendreP2.Proofs.H25.paymentPaid34`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow34.lean 第 27 行](PaymentRow34.lean#L27)

```lean
theorem paymentPaid34 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ paymentTrees34) :
    ∃ c, (packedRow 33).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 33).band.Contains (logX n) →
        singletonPaid (frozenRow 33).band n (rowStep 33 c)
```

### `LegendreP2.Proofs.H25.paymentChecked35`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow35.lean 第 17 行](PaymentRow35.lean#L17)

```lean
theorem paymentChecked35 :
    paymentTrees35.all (fun p => indexedPayment 34 p.1 p.2) = true
```

### `LegendreP2.Proofs.H25.paymentPaid35`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow35.lean 第 21 行](PaymentRow35.lean#L21)

```lean
theorem paymentPaid35 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ paymentTrees35) :
    ∃ c, (packedRow 34).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 34).band.Contains (logX n) →
        singletonPaid (frozenRow 34).band n (rowStep 34 c)
```

### `LegendreP2.Proofs.H25.paymentChecked36`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow36.lean 第 25 行](PaymentRow36.lean#L25)

```lean
theorem paymentChecked36 :
    paymentTrees36.all (fun p => indexedPayment 35 p.1 p.2) = true
```

### `LegendreP2.Proofs.H25.paymentPaid36`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow36.lean 第 29 行](PaymentRow36.lean#L29)

```lean
theorem paymentPaid36 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ paymentTrees36) :
    ∃ c, (packedRow 35).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 35).band.Contains (logX n) →
        singletonPaid (frozenRow 35).band n (rowStep 35 c)
```

### `LegendreP2.Proofs.H25.paymentChecked37`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow37.lean 第 24 行](PaymentRow37.lean#L24)

```lean
theorem paymentChecked37 :
    paymentTrees37.all (fun p => indexedPayment 36 p.1 p.2) = true
```

### `LegendreP2.Proofs.H25.paymentPaid37`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow37.lean 第 28 行](PaymentRow37.lean#L28)

```lean
theorem paymentPaid37 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ paymentTrees37) :
    ∃ c, (packedRow 36).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 36).band.Contains (logX n) →
        singletonPaid (frozenRow 36).band n (rowStep 36 c)
```

### `LegendreP2.Proofs.H25.paymentChecked38`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow38.lean 第 19 行](PaymentRow38.lean#L19)

```lean
theorem paymentChecked38 :
    paymentTrees38.all (fun p => indexedPayment 37 p.1 p.2) = true
```

### `LegendreP2.Proofs.H25.paymentPaid38`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow38.lean 第 23 行](PaymentRow38.lean#L23)

```lean
theorem paymentPaid38 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ paymentTrees38) :
    ∃ c, (packedRow 37).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 37).band.Contains (logX n) →
        singletonPaid (frozenRow 37).band n (rowStep 37 c)
```

### `LegendreP2.Proofs.H25.Prefix.initial_bounds`

命名空间 `LegendreP2.Proofs.H25.Prefix`。[Prefix.lean 第 68 行](Prefix.lean#L68)

```lean
theorem initial_bounds : SieveBounds [] initialEntry
```

### `LegendreP2.Proofs.H25.Prefix.step_bounds`

命名空间 `LegendreP2.Proofs.H25.Prefix`。[Prefix.lean 第 184 行](Prefix.lean#L184)

```lean
theorem step_bounds {ps : List ℕ} {v : Entries} (hv : SieveBounds ps v) (p s : ℕ) (hshift : p*16^s ≤ 17^s)
    (hp : p.Prime) (hc : ∀ q ∈ ps, Nat.Coprime q p) :
    SieveBounds (p::ps) (sieveEntryStep v p s)
```

### `LegendreP2.Proofs.H25.Prefix.prefixMassUpper`

命名空间 `LegendreP2.Proofs.H25.Prefix`。[Prefix.lean 第 221 行](Prefix.lean#L221)

```lean
theorem prefixMassUpper (v : DensityTable)
    (n q k : ℕ) (δ : ℝ) (hn : 0 < n) (hq : 0 < q) (hd : 1/5 ≤ δ ∧ δ ≤ 1/2)
    (hk : k < 512) (cap : ((17/16):ℝ)^k*q ≤ ((1-δ)*(2*n))*32) :
    divSiftMass n δ v.primes q ≤ ((1-δ)*(2*n)/q)*((v.entries k).hi:ℝ)/sieveScale
```

### `LegendreP2.Proofs.H25.prefixCell_paid`

命名空间 `LegendreP2.Proofs.H25`。[PrefixCell.lean 第 57 行](PrefixCell.lean#L57)

```lean
theorem prefixCell_paid (t : DensityTable) (k : ℕ) {r : BandRow} {hi : ℚ} {e : AbelStep}
    (hh : r.hi = some hi) (ok : prefixCellCheck t k r hi e = true) (n : ℕ)
    (hn : 1 ≤ n) (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, G25.InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e
```

### `LegendreP2.Proofs.H25.prefixSlabsChecked36`

命名空间 `LegendreP2.Proofs.H25`。[PrefixSlabRow36.lean 第 44 行](PrefixSlabRow36.lean#L44)

```lean
theorem prefixSlabsChecked36 : prefixSlabs36.all
    (fun p => prefixSlabAt Prefix.lookupTable 35 p.1 p.2) = true
```

### `LegendreP2.Proofs.H25.prefixSlabsPaid36`

命名空间 `LegendreP2.Proofs.H25`。[PrefixSlabRow36.lean 第 48 行](PrefixSlabRow36.lean#L48)

```lean
theorem prefixSlabsPaid36 (j : ℕ) (t : PrefixSlab) (hm : (j,t) ∈ prefixSlabs36) :
    ∃ c, (packedRow 35).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 35).band.Contains (logX n) →
        singletonPaid (frozenRow 35).band n (rowStep 35 c)
```

### `LegendreP2.Proofs.H25.prefixSlabsChecked37`

命名空间 `LegendreP2.Proofs.H25`。[PrefixSlabRow37.lean 第 34 行](PrefixSlabRow37.lean#L34)

```lean
theorem prefixSlabsChecked37 : prefixSlabs37.all
    (fun p => prefixSlabAt Prefix.lookupTable 36 p.1 p.2) = true
```

### `LegendreP2.Proofs.H25.prefixSlabsPaid37`

命名空间 `LegendreP2.Proofs.H25`。[PrefixSlabRow37.lean 第 38 行](PrefixSlabRow37.lean#L38)

```lean
theorem prefixSlabsPaid37 (j : ℕ) (t : PrefixSlab) (hm : (j,t) ∈ prefixSlabs37) :
    ∃ c, (packedRow 36).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 36).band.Contains (logX n) →
        singletonPaid (frozenRow 36).band n (rowStep 36 c)
```

### `LegendreP2.Proofs.H25.prefixSlabsChecked38`

命名空间 `LegendreP2.Proofs.H25`。[PrefixSlabRow38.lean 第 48 行](PrefixSlabRow38.lean#L48)

```lean
theorem prefixSlabsChecked38 : prefixSlabs38.all
    (fun p => prefixSlabAt Prefix.lookupTable 37 p.1 p.2) = true
```

### `LegendreP2.Proofs.H25.prefixSlabsPaid38`

命名空间 `LegendreP2.Proofs.H25`。[PrefixSlabRow38.lean 第 52 行](PrefixSlabRow38.lean#L52)

```lean
theorem prefixSlabsPaid38 (j : ℕ) (t : PrefixSlab) (hm : (j,t) ∈ prefixSlabs38) :
    ∃ c, (packedRow 37).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 37).band.Contains (logX n) →
        singletonPaid (frozenRow 37).band n (rowStep 37 c)
```

### `LegendreP2.Proofs.H25.PrefixSlab.sound`

命名空间 `LegendreP2.Proofs.H25`。[PrefixSlabs.lean 第 23 行](PrefixSlabs.lean#L23)

```lean
theorem PrefixSlab.sound (tables : ℕ → Prefix.DensityTable) (t : PrefixSlab)
    {r : BandRow} {b : ℚ} {e : AbelStep} (hb : r.hi = some b)
    (ok : t.check tables r b e = true) (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n))
    (hk : (r.kernel n).Valid) (domain : ∀ q, InCell r n e q →
      (r.kernel n).z ≤ q ∧ (q : ℝ) < (r.kernel n).y) : singletonPaid r n e
```

### `LegendreP2.Proofs.H25.prefixSlabAt_sound`

命名空间 `LegendreP2.Proofs.H25`。[PrefixSlabs.lean 第 44 行](PrefixSlabs.lean#L44)

```lean
theorem prefixSlabAt_sound (tables : ℕ → Prefix.DensityTable) (i : Fin 38) (j : ℕ) (t : PrefixSlab)
    (ok : prefixSlabAt tables i j t = true) :
    ∃ c, (packedRow i).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow i).band.Contains (logX n) →
        singletonPaid (frozenRow i).band n (rowStep i c)
```

### `LegendreP2.Proofs.H25.WideSplit.sound`

命名空间 `LegendreP2.Proofs.H25`。[Refined2310.lean 第 25 行](Refined2310.lean#L25)

```lean
theorem WideSplit.sound (t : WideSplit) {r : BandRow} {b : ℚ} {e : AbelStep}
    (hb : r.hi = some b) (ok : t.check r b e = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) : singletonPaid r n e
```

### `LegendreP2.Proofs.H25.wideSplitAt_paid`

命名空间 `LegendreP2.Proofs.H25`。[Refined2310.lean 第 57 行](Refined2310.lean#L57)

```lean
theorem wideSplitAt_paid (i : Fin 38) (j : ℕ) (t : WideSplit)
    (ok : wideSplitAt i j t = true) : PaidIndex i j
```

### `LegendreP2.Proofs.H25.Refined2310Row38.count`

命名空间 `LegendreP2.Proofs.H25.Refined2310Row38`。[Refined2310Row38.lean 第 29 行](Refined2310Row38.lean#L29)

```lean
theorem count : known.indices.card = 182
```

### `LegendreP2.Proofs.H25.Refined2310Row38.paid`

命名空间 `LegendreP2.Proofs.H25.Refined2310Row38`。[Refined2310Row38.lean 第 31 行](Refined2310Row38.lean#L31)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 37 j
```

### `LegendreP2.Proofs.H25.Refined2310Row38.receipt`

命名空间 `LegendreP2.Proofs.H25.Refined2310Row38`。[Refined2310Row38.lean 第 33 行](Refined2310Row38.lean#L33)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 37).codes.length → j ∉ known.indices → PaidIndex 37 j) :
    FrozenRowReceipt 37
```

### `LegendreP2.Proofs.H25.refined38_le_withLP`

命名空间 `LegendreP2.Proofs.H25`。[RefinedLP38.lean 第 11 行](RefinedLP38.lean#L11)

```lean
theorem refined38_le_withLP (counts : LPCounts lpTable38) :
    Refined2310Row38.known.indices ⊆ (withLP38 counts).indices
```

### `LegendreP2.Proofs.H25.remainingLP38_count`

命名空间 `LegendreP2.Proofs.H25`。[RefinedLP38.lean 第 16 行](RefinedLP38.lean#L16)

```lean
theorem remainingLP38_count (counts : LPCounts lpTable38) :
    ((withLP38 counts).indices \ Refined2310Row38.known.indices).card = 76
```

### `LegendreP2.Proofs.H25.prefixAt_paid`

命名空间 `LegendreP2.Proofs.H25`。[Registry.lean 第 44 行](Registry.lean#L44)

```lean
theorem prefixAt_paid (i : Fin 38) (v : ℕ × ℕ × ℕ) (ok : prefixAt i v = true) : PaidIndex i v.1
```

### `LegendreP2.Proofs.H25.PaidBatch.receipt`

命名空间 `LegendreP2.Proofs.H25`。[Registry.lean 第 73 行](Registry.lean#L73)

```lean
theorem PaidBatch.receipt {i : Fin 38} (b : PaidBatch i) (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow i).codes.length → j ∉ b.indices → PaidIndex i j) :
    FrozenRowReceipt i
```

### `LegendreP2.Proofs.H25.PaidBatch.completeReceipt`

命名空间 `LegendreP2.Proofs.H25`。[Registry.lean 第 83 行](Registry.lean#L83)

```lean
theorem PaidBatch.completeReceipt {i : Fin 38} (b : PaidBatch i)
    (pe : LegendreInputs.PrimeEstimates) (ok : b.completeCheck = true) : FrozenRowReceipt i
```

### `LegendreP2.Proofs.H25.Row17.count`

命名空间 `LegendreP2.Proofs.H25.Row17`。[Row17.lean 第 505 行](Row17.lean#L505)

```lean
theorem count : known.indices.card = 485
```

### `LegendreP2.Proofs.H25.Row17.paid`

命名空间 `LegendreP2.Proofs.H25.Row17`。[Row17.lean 第 507 行](Row17.lean#L507)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 16 j
```

### `LegendreP2.Proofs.H25.Row17.receipt`

命名空间 `LegendreP2.Proofs.H25.Row17`。[Row17.lean 第 509 行](Row17.lean#L509)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 16).codes.length → j ∉ known.indices → PaidIndex 16 j) :
    FrozenRowReceipt 16
```

### `LegendreP2.Proofs.H25.Row18.count`

命名空间 `LegendreP2.Proofs.H25.Row18`。[Row18.lean 第 450 行](Row18.lean#L450)

```lean
theorem count : known.indices.card = 435
```

### `LegendreP2.Proofs.H25.Row18.paid`

命名空间 `LegendreP2.Proofs.H25.Row18`。[Row18.lean 第 452 行](Row18.lean#L452)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 17 j
```

### `LegendreP2.Proofs.H25.Row18.receipt`

命名空间 `LegendreP2.Proofs.H25.Row18`。[Row18.lean 第 454 行](Row18.lean#L454)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 17).codes.length → j ∉ known.indices → PaidIndex 17 j) :
    FrozenRowReceipt 17
```

### `LegendreP2.Proofs.H25.Row19.count`

命名空间 `LegendreP2.Proofs.H25.Row19`。[Row19.lean 第 323 行](Row19.lean#L323)

```lean
theorem count : known.indices.card = 464
```

### `LegendreP2.Proofs.H25.Row19.paid`

命名空间 `LegendreP2.Proofs.H25.Row19`。[Row19.lean 第 325 行](Row19.lean#L325)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 18 j
```

### `LegendreP2.Proofs.H25.Row19.receipt`

命名空间 `LegendreP2.Proofs.H25.Row19`。[Row19.lean 第 327 行](Row19.lean#L327)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 18).codes.length → j ∉ known.indices → PaidIndex 18 j) :
    FrozenRowReceipt 18
```

### `LegendreP2.Proofs.H25.Row20.count`

命名空间 `LegendreP2.Proofs.H25.Row20`。[Row20.lean 第 405 行](Row20.lean#L405)

```lean
theorem count : known.indices.card = 378
```

### `LegendreP2.Proofs.H25.Row20.paid`

命名空间 `LegendreP2.Proofs.H25.Row20`。[Row20.lean 第 407 行](Row20.lean#L407)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 19 j
```

### `LegendreP2.Proofs.H25.Row20.receipt`

命名空间 `LegendreP2.Proofs.H25.Row20`。[Row20.lean 第 409 行](Row20.lean#L409)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 19).codes.length → j ∉ known.indices → PaidIndex 19 j) :
    FrozenRowReceipt 19
```

### `LegendreP2.Proofs.H25.Row21.count`

命名空间 `LegendreP2.Proofs.H25.Row21`。[Row21.lean 第 349 行](Row21.lean#L349)

```lean
theorem count : known.indices.card = 325
```

### `LegendreP2.Proofs.H25.Row21.paid`

命名空间 `LegendreP2.Proofs.H25.Row21`。[Row21.lean 第 351 行](Row21.lean#L351)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 20 j
```

### `LegendreP2.Proofs.H25.Row21.receipt`

命名空间 `LegendreP2.Proofs.H25.Row21`。[Row21.lean 第 353 行](Row21.lean#L353)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 20).codes.length → j ∉ known.indices → PaidIndex 20 j) :
    FrozenRowReceipt 20
```

### `LegendreP2.Proofs.H25.Row22.count`

命名空间 `LegendreP2.Proofs.H25.Row22`。[Row22.lean 第 296 行](Row22.lean#L296)

```lean
theorem count : known.indices.card = 274
```

### `LegendreP2.Proofs.H25.Row22.paid`

命名空间 `LegendreP2.Proofs.H25.Row22`。[Row22.lean 第 298 行](Row22.lean#L298)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 21 j
```

### `LegendreP2.Proofs.H25.Row22.receipt`

命名空间 `LegendreP2.Proofs.H25.Row22`。[Row22.lean 第 300 行](Row22.lean#L300)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 21).codes.length → j ∉ known.indices → PaidIndex 21 j) :
    FrozenRowReceipt 21
```

### `LegendreP2.Proofs.H25.Row23.count`

命名空间 `LegendreP2.Proofs.H25.Row23`。[Row23.lean 第 266 行](Row23.lean#L266)

```lean
theorem count : known.indices.card = 245
```

### `LegendreP2.Proofs.H25.Row23.paid`

命名空间 `LegendreP2.Proofs.H25.Row23`。[Row23.lean 第 268 行](Row23.lean#L268)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 22 j
```

### `LegendreP2.Proofs.H25.Row23.receipt`

命名空间 `LegendreP2.Proofs.H25.Row23`。[Row23.lean 第 270 行](Row23.lean#L270)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 22).codes.length → j ∉ known.indices → PaidIndex 22 j) :
    FrozenRowReceipt 22
```

### `LegendreP2.Proofs.H25.Row24.count`

命名空间 `LegendreP2.Proofs.H25.Row24`。[Row24.lean 第 247 行](Row24.lean#L247)

```lean
theorem count : known.indices.card = 226
```

### `LegendreP2.Proofs.H25.Row24.paid`

命名空间 `LegendreP2.Proofs.H25.Row24`。[Row24.lean 第 249 行](Row24.lean#L249)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 23 j
```

### `LegendreP2.Proofs.H25.Row24.receipt`

命名空间 `LegendreP2.Proofs.H25.Row24`。[Row24.lean 第 251 行](Row24.lean#L251)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 23).codes.length → j ∉ known.indices → PaidIndex 23 j) :
    FrozenRowReceipt 23
```

### `LegendreP2.Proofs.H25.Row25.count`

命名空间 `LegendreP2.Proofs.H25.Row25`。[Row25.lean 第 236 行](Row25.lean#L236)

```lean
theorem count : known.indices.card = 217
```

### `LegendreP2.Proofs.H25.Row25.paid`

命名空间 `LegendreP2.Proofs.H25.Row25`。[Row25.lean 第 238 行](Row25.lean#L238)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 24 j
```

### `LegendreP2.Proofs.H25.Row25.receipt`

命名空间 `LegendreP2.Proofs.H25.Row25`。[Row25.lean 第 240 行](Row25.lean#L240)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 24).codes.length → j ∉ known.indices → PaidIndex 24 j) :
    FrozenRowReceipt 24
```

### `LegendreP2.Proofs.H25.Row26.count`

命名空间 `LegendreP2.Proofs.H25.Row26`。[Row26.lean 第 253 行](Row26.lean#L253)

```lean
theorem count : known.indices.card = 234
```

### `LegendreP2.Proofs.H25.Row26.paid`

命名空间 `LegendreP2.Proofs.H25.Row26`。[Row26.lean 第 255 行](Row26.lean#L255)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 25 j
```

### `LegendreP2.Proofs.H25.Row26.receipt`

命名空间 `LegendreP2.Proofs.H25.Row26`。[Row26.lean 第 257 行](Row26.lean#L257)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 25).codes.length → j ∉ known.indices → PaidIndex 25 j) :
    FrozenRowReceipt 25
```

### `LegendreP2.Proofs.H25.Row27.count`

命名空间 `LegendreP2.Proofs.H25.Row27`。[Row27.lean 第 217 行](Row27.lean#L217)

```lean
theorem count : known.indices.card = 195
```

### `LegendreP2.Proofs.H25.Row27.paid`

命名空间 `LegendreP2.Proofs.H25.Row27`。[Row27.lean 第 219 行](Row27.lean#L219)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 26 j
```

### `LegendreP2.Proofs.H25.Row27.receipt`

命名空间 `LegendreP2.Proofs.H25.Row27`。[Row27.lean 第 221 行](Row27.lean#L221)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 26).codes.length → j ∉ known.indices → PaidIndex 26 j) :
    FrozenRowReceipt 26
```

### `LegendreP2.Proofs.H25.Row28.count`

命名空间 `LegendreP2.Proofs.H25.Row28`。[Row28.lean 第 210 行](Row28.lean#L210)

```lean
theorem count : known.indices.card = 185
```

### `LegendreP2.Proofs.H25.Row28.paid`

命名空间 `LegendreP2.Proofs.H25.Row28`。[Row28.lean 第 212 行](Row28.lean#L212)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 27 j
```

### `LegendreP2.Proofs.H25.Row28.receipt`

命名空间 `LegendreP2.Proofs.H25.Row28`。[Row28.lean 第 214 行](Row28.lean#L214)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 27).codes.length → j ∉ known.indices → PaidIndex 27 j) :
    FrozenRowReceipt 27
```

### `LegendreP2.Proofs.H25.Row29.count`

命名空间 `LegendreP2.Proofs.H25.Row29`。[Row29.lean 第 200 行](Row29.lean#L200)

```lean
theorem count : known.indices.card = 175
```

### `LegendreP2.Proofs.H25.Row29.paid`

命名空间 `LegendreP2.Proofs.H25.Row29`。[Row29.lean 第 202 行](Row29.lean#L202)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 28 j
```

### `LegendreP2.Proofs.H25.Row29.receipt`

命名空间 `LegendreP2.Proofs.H25.Row29`。[Row29.lean 第 204 行](Row29.lean#L204)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 28).codes.length → j ∉ known.indices → PaidIndex 28 j) :
    FrozenRowReceipt 28
```

### `LegendreP2.Proofs.H25.Row30.count`

命名空间 `LegendreP2.Proofs.H25.Row30`。[Row30.lean 第 185 行](Row30.lean#L185)

```lean
theorem count : known.indices.card = 159
```

### `LegendreP2.Proofs.H25.Row30.paid`

命名空间 `LegendreP2.Proofs.H25.Row30`。[Row30.lean 第 187 行](Row30.lean#L187)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 29 j
```

### `LegendreP2.Proofs.H25.Row30.receipt`

命名空间 `LegendreP2.Proofs.H25.Row30`。[Row30.lean 第 189 行](Row30.lean#L189)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 29).codes.length → j ∉ known.indices → PaidIndex 29 j) :
    FrozenRowReceipt 29
```

### `LegendreP2.Proofs.H25.Row31.count`

命名空间 `LegendreP2.Proofs.H25.Row31`。[Row31.lean 第 171 行](Row31.lean#L171)

```lean
theorem count : known.indices.card = 150
```

### `LegendreP2.Proofs.H25.Row31.paid`

命名空间 `LegendreP2.Proofs.H25.Row31`。[Row31.lean 第 173 行](Row31.lean#L173)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 30 j
```

### `LegendreP2.Proofs.H25.Row31.receipt`

命名空间 `LegendreP2.Proofs.H25.Row31`。[Row31.lean 第 175 行](Row31.lean#L175)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 30).codes.length → j ∉ known.indices → PaidIndex 30 j) :
    FrozenRowReceipt 30
```

### `LegendreP2.Proofs.H25.Row32.count`

命名空间 `LegendreP2.Proofs.H25.Row32`。[Row32.lean 第 126 行](Row32.lean#L126)

```lean
theorem count : known.indices.card = 199
```

### `LegendreP2.Proofs.H25.Row32.paid`

命名空间 `LegendreP2.Proofs.H25.Row32`。[Row32.lean 第 128 行](Row32.lean#L128)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 31 j
```

### `LegendreP2.Proofs.H25.Row32.receipt`

命名空间 `LegendreP2.Proofs.H25.Row32`。[Row32.lean 第 130 行](Row32.lean#L130)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 31).codes.length → j ∉ known.indices → PaidIndex 31 j) :
    FrozenRowReceipt 31
```

### `LegendreP2.Proofs.H25.Row33.count`

命名空间 `LegendreP2.Proofs.H25.Row33`。[Row33.lean 第 133 行](Row33.lean#L133)

```lean
theorem count : known.indices.card = 205
```

### `LegendreP2.Proofs.H25.Row33.paid`

命名空间 `LegendreP2.Proofs.H25.Row33`。[Row33.lean 第 135 行](Row33.lean#L135)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 32 j
```

### `LegendreP2.Proofs.H25.Row33.receipt`

命名空间 `LegendreP2.Proofs.H25.Row33`。[Row33.lean 第 137 行](Row33.lean#L137)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 32).codes.length → j ∉ known.indices → PaidIndex 32 j) :
    FrozenRowReceipt 32
```

### `LegendreP2.Proofs.H25.Row34.count`

命名空间 `LegendreP2.Proofs.H25.Row34`。[Row34.lean 第 121 行](Row34.lean#L121)

```lean
theorem count : known.indices.card = 180
```

### `LegendreP2.Proofs.H25.Row34.paid`

命名空间 `LegendreP2.Proofs.H25.Row34`。[Row34.lean 第 123 行](Row34.lean#L123)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 33 j
```

### `LegendreP2.Proofs.H25.Row34.receipt`

命名空间 `LegendreP2.Proofs.H25.Row34`。[Row34.lean 第 125 行](Row34.lean#L125)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 33).codes.length → j ∉ known.indices → PaidIndex 33 j) :
    FrozenRowReceipt 33
```

### `LegendreP2.Proofs.H25.Row35.count`

命名空间 `LegendreP2.Proofs.H25.Row35`。[Row35.lean 第 126 行](Row35.lean#L126)

```lean
theorem count : known.indices.card = 191
```

### `LegendreP2.Proofs.H25.Row35.paid`

命名空间 `LegendreP2.Proofs.H25.Row35`。[Row35.lean 第 128 行](Row35.lean#L128)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 34 j
```

### `LegendreP2.Proofs.H25.Row35.receipt`

命名空间 `LegendreP2.Proofs.H25.Row35`。[Row35.lean 第 130 行](Row35.lean#L130)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 34).codes.length → j ∉ known.indices → PaidIndex 34 j) :
    FrozenRowReceipt 34
```

### `LegendreP2.Proofs.H25.Row36.count`

命名空间 `LegendreP2.Proofs.H25.Row36`。[Row36.lean 第 88 行](Row36.lean#L88)

```lean
theorem count : known.indices.card = 185
```

### `LegendreP2.Proofs.H25.Row36.paid`

命名空间 `LegendreP2.Proofs.H25.Row36`。[Row36.lean 第 90 行](Row36.lean#L90)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 35 j
```

### `LegendreP2.Proofs.H25.Row36.receipt`

命名空间 `LegendreP2.Proofs.H25.Row36`。[Row36.lean 第 92 行](Row36.lean#L92)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 35).codes.length → j ∉ known.indices → PaidIndex 35 j) :
    FrozenRowReceipt 35
```

### `LegendreP2.Proofs.H25.Row37.count`

命名空间 `LegendreP2.Proofs.H25.Row37`。[Row37.lean 第 92 行](Row37.lean#L92)

```lean
theorem count : known.indices.card = 175
```

### `LegendreP2.Proofs.H25.Row37.paid`

命名空间 `LegendreP2.Proofs.H25.Row37`。[Row37.lean 第 94 行](Row37.lean#L94)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 36 j
```

### `LegendreP2.Proofs.H25.Row37.receipt`

命名空间 `LegendreP2.Proofs.H25.Row37`。[Row37.lean 第 96 行](Row37.lean#L96)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 36).codes.length → j ∉ known.indices → PaidIndex 36 j) :
    FrozenRowReceipt 36
```

### `LegendreP2.Proofs.H25.Row38.count`

命名空间 `LegendreP2.Proofs.H25.Row38`。[Row38.lean 第 78 行](Row38.lean#L78)

```lean
theorem count : known.indices.card = 177
```

### `LegendreP2.Proofs.H25.Row38.paid`

命名空间 `LegendreP2.Proofs.H25.Row38`。[Row38.lean 第 80 行](Row38.lean#L80)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 37 j
```

### `LegendreP2.Proofs.H25.Row38.receipt`

命名空间 `LegendreP2.Proofs.H25.Row38`。[Row38.lean 第 82 行](Row38.lean#L82)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 37).codes.length → j ∉ known.indices → PaidIndex 37 j) :
    FrozenRowReceipt 37
```

### `LegendreP2.Proofs.H25.paidIndex_intro`

命名空间 `LegendreP2.Proofs.H25`。[RowAssembly.lean 第 18 行](RowAssembly.lean#L18)

```lean
theorem paidIndex_intro {i : Fin 38} {j : ℕ}
    (h : ∃ a, (packedRow i).codes[j]? = some a ∧ ∀ n : ℕ, 1 ≤ n →
      (frozenRow i).band.Contains (logX n) → singletonPaid (frozenRow i).band n (rowStep i a)) :
    PaidIndex i j
```

### `LegendreP2.Proofs.H25.rowReceipt_of_partition`

命名空间 `LegendreP2.Proofs.H25`。[RowAssembly.lean 第 36 行](RowAssembly.lean#L36)

```lean
theorem rowReceipt_of_partition (pe : LegendreInputs.PrimeEstimates) (i : Fin 38)
    (registered : ℕ → Prop)
    (closed : ∀ j, registered j → PaidIndex i j)
    (rest : ∀ j, j < (packedRow i).codes.length → ¬ registered j → PaidIndex i j) :
    FrozenRowReceipt i
```

### `LegendreP2.Proofs.H25.rowNegative_of_receipt`

命名空间 `LegendreP2.Proofs.H25`。[RowAssembly.lean 第 56 行](RowAssembly.lean#L56)

```lean
theorem rowNegative_of_receipt (i : Fin 38) (h : FrozenRowReceipt i) (n : ℕ)
    (hn : 1 ≤ n) (hc : (frozenRow i).band.Contains (logX n)) :
    let r := (frozenRow i).band
    negativeTotal n r.delta (r.kernel n) ≤ r.unitMass n * r.cost
```

### `LegendreP2.Proofs.H25.wheelChecked33`

命名空间 `LegendreP2.Proofs.H25`。[WheelRow33.lean 第 17 行](WheelRow33.lean#L17)

```lean
theorem wheelChecked33 :
    wheelCases33.all (fun p => indexedPayment 32 p.1 p.2) = true
```

### `LegendreP2.Proofs.H25.wheelPaid33`

命名空间 `LegendreP2.Proofs.H25`。[WheelRow33.lean 第 21 行](WheelRow33.lean#L21)

```lean
theorem wheelPaid33 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ wheelCases33) :
    ∃ c, (packedRow 32).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 32).band.Contains (logX n) →
        singletonPaid (frozenRow 32).band n (rowStep 32 c)
```

### `LegendreP2.Proofs.H25.wheelChecked34`

命名空间 `LegendreP2.Proofs.H25`。[WheelRow34.lean 第 20 行](WheelRow34.lean#L20)

```lean
theorem wheelChecked34 :
    wheelCases34.all (fun p => indexedPayment 33 p.1 p.2) = true
```

### `LegendreP2.Proofs.H25.wheelPaid34`

命名空间 `LegendreP2.Proofs.H25`。[WheelRow34.lean 第 24 行](WheelRow34.lean#L24)

```lean
theorem wheelPaid34 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ wheelCases34) :
    ∃ c, (packedRow 33).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 33).band.Contains (logX n) →
        singletonPaid (frozenRow 33).band n (rowStep 33 c)
```

### `LegendreP2.Proofs.H25.wheelChecked35`

命名空间 `LegendreP2.Proofs.H25`。[WheelRow35.lean 第 17 行](WheelRow35.lean#L17)

```lean
theorem wheelChecked35 :
    wheelCases35.all (fun p => indexedPayment 34 p.1 p.2) = true
```

### `LegendreP2.Proofs.H25.wheelPaid35`

命名空间 `LegendreP2.Proofs.H25`。[WheelRow35.lean 第 21 行](WheelRow35.lean#L21)

```lean
theorem wheelPaid35 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ wheelCases35) :
    ∃ c, (packedRow 34).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 34).band.Contains (logX n) →
        singletonPaid (frozenRow 34).band n (rowStep 34 c)
```

### `LegendreP2.Proofs.H25.wheelChecked36`

命名空间 `LegendreP2.Proofs.H25`。[WheelRow36.lean 第 18 行](WheelRow36.lean#L18)

```lean
theorem wheelChecked36 :
    wheelCases36.all (fun p => indexedPayment 35 p.1 p.2) = true
```

### `LegendreP2.Proofs.H25.wheelPaid36`

命名空间 `LegendreP2.Proofs.H25`。[WheelRow36.lean 第 22 行](WheelRow36.lean#L22)

```lean
theorem wheelPaid36 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ wheelCases36) :
    ∃ c, (packedRow 35).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 35).band.Contains (logX n) →
        singletonPaid (frozenRow 35).band n (rowStep 35 c)
```

### `LegendreP2.Proofs.H25.wheelChecked37`

命名空间 `LegendreP2.Proofs.H25`。[WheelRow37.lean 第 19 行](WheelRow37.lean#L19)

```lean
theorem wheelChecked37 :
    wheelCases37.all (fun p => indexedPayment 36 p.1 p.2) = true
```

### `LegendreP2.Proofs.H25.wheelPaid37`

命名空间 `LegendreP2.Proofs.H25`。[WheelRow37.lean 第 23 行](WheelRow37.lean#L23)

```lean
theorem wheelPaid37 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ wheelCases37) :
    ∃ c, (packedRow 36).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 36).band.Contains (logX n) →
        singletonPaid (frozenRow 36).band n (rowStep 36 c)
```

### `LegendreP2.Proofs.H25.wheelChecked38`

命名空间 `LegendreP2.Proofs.H25`。[WheelRow38.lean 第 16 行](WheelRow38.lean#L16)

```lean
theorem wheelChecked38 :
    wheelCases38.all (fun p => indexedPayment 37 p.1 p.2) = true
```

### `LegendreP2.Proofs.H25.wheelPaid38`

命名空间 `LegendreP2.Proofs.H25`。[WheelRow38.lean 第 20 行](WheelRow38.lean#L20)

```lean
theorem wheelPaid38 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ wheelCases38) :
    ∃ c, (packedRow 37).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 37).band.Contains (logX n) →
        singletonPaid (frozenRow 37).band n (rowStep 37 c)
```

### `LegendreP2.Proofs.H25.baseChecked18A`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquare18A.lean 第 92 行](WheelSquare18A.lean#L92)

```lean
theorem baseChecked18A : base18A.check = true
```

### `LegendreP2.Proofs.H25.baseChecked19A`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquare19A.lean 第 129 行](WheelSquare19A.lean#L129)

```lean
theorem baseChecked19A : base19A.check = true
```

### `LegendreP2.Proofs.H25.baseChecked19B`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquare19B.lean 第 153 行](WheelSquare19B.lean#L153)

```lean
theorem baseChecked19B : base19B.check = true
```

### `LegendreP2.Proofs.H25.baseChecked20A`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquare20A.lean 第 206 行](WheelSquare20A.lean#L206)

```lean
theorem baseChecked20A : base20A.check = true
```

### `LegendreP2.Proofs.H25.squareAPI`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareAPI.lean 第 18 行](WheelSquareAPI.lean#L18)

```lean
theorem squareAPI : SelbergAPI
```

### `LegendreP2.Proofs.H25.bucket1400Checked1`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBucket1400Block000.lean 第 9 行](WheelSquareBucket1400Block000.lean#L9)

```lean
theorem bucket1400Checked1 :
    lcmPriceTerms (bucketTerms bucket1400Weights bucket1400Group1 bucket1400Support0) ≤ bucket1400Expense1
```

### `LegendreP2.Proofs.H25.bucket1400Checked2`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBucket1400Block000.lean 第 13 行](WheelSquareBucket1400Block000.lean#L13)

```lean
theorem bucket1400Checked2 :
    lcmPriceTerms (bucketTerms bucket1400Weights bucket1400Group2 bucket1400Support1) ≤ bucket1400Expense2
```

### `LegendreP2.Proofs.H25.bucket1400Checked3`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBucket1400Block000.lean 第 17 行](WheelSquareBucket1400Block000.lean#L17)

```lean
theorem bucket1400Checked3 :
    lcmPriceTerms (bucketTerms bucket1400Weights bucket1400Group3 bucket1400Support2) ≤ bucket1400Expense3
```

### `LegendreP2.Proofs.H25.bucket1400Checked4`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBucket1400Block000.lean 第 21 行](WheelSquareBucket1400Block000.lean#L21)

```lean
theorem bucket1400Checked4 :
    lcmPriceTerms (bucketTerms bucket1400Weights bucket1400Group4 bucket1400Support3) ≤ bucket1400Expense4
```

### `LegendreP2.Proofs.H25.bucket1400Shard000`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBucket1400Block000.lean 第 24 行](WheelSquareBucket1400Block000.lean#L24)

```lean
theorem bucket1400Shard000 (previous : LcmBuckets bucket1400Weights bucket1400Support0 bucket1400Total0) :
    LcmBuckets bucket1400Weights bucket1400Support4 bucket1400Total4
```

### `LegendreP2.Proofs.H25.bucket1400Checked5`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBucket1400Block001.lean 第 9 行](WheelSquareBucket1400Block001.lean#L9)

```lean
theorem bucket1400Checked5 :
    lcmPriceTerms (bucketTerms bucket1400Weights bucket1400Group5 bucket1400Support4) ≤ bucket1400Expense5
```

### `LegendreP2.Proofs.H25.bucket1400Checked6`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBucket1400Block001.lean 第 13 行](WheelSquareBucket1400Block001.lean#L13)

```lean
theorem bucket1400Checked6 :
    lcmPriceTerms (bucketTerms bucket1400Weights bucket1400Group6 bucket1400Support5) ≤ bucket1400Expense6
```

### `LegendreP2.Proofs.H25.bucket1400Checked7`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBucket1400Block001.lean 第 17 行](WheelSquareBucket1400Block001.lean#L17)

```lean
theorem bucket1400Checked7 :
    lcmPriceTerms (bucketTerms bucket1400Weights bucket1400Group7 bucket1400Support6) ≤ bucket1400Expense7
```

### `LegendreP2.Proofs.H25.bucket1400Checked8`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBucket1400Block001.lean 第 21 行](WheelSquareBucket1400Block001.lean#L21)

```lean
theorem bucket1400Checked8 :
    lcmPriceTerms (bucketTerms bucket1400Weights bucket1400Group8 bucket1400Support7) ≤ bucket1400Expense8
```

### `LegendreP2.Proofs.H25.bucket1400Shard001`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBucket1400Block001.lean 第 24 行](WheelSquareBucket1400Block001.lean#L24)

```lean
theorem bucket1400Shard001 (previous : LcmBuckets bucket1400Weights bucket1400Support4 bucket1400Total4) :
    LcmBuckets bucket1400Weights bucket1400Support8 bucket1400Total8
```

### `LegendreP2.Proofs.H25.bucket1400WeightsChecked`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBucket1400Weights.lean 第 237 行](WheelSquareBucket1400Weights.lean#L237)

```lean
theorem bucket1400WeightsChecked : integerWeightCheck 1400 1400 7386384645774849764591281651853276383483603514228654297974520490673765540905295078006925444812214438427086914470109516833046683435695 bucket1400Weights = true
```

### `LegendreP2.Proofs.H25.bucket1600WeightsChecked`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBucket1600Weights.lean 第 282 行](WheelSquareBucket1600Weights.lean#L282)

```lean
theorem bucket1600WeightsChecked : integerWeightCheck 1600 1600 8729692313081250531765575925049882989389592502630088845419259294130258809796607385945962321980789797291661786950859456759341012758030043228528391157711805 bucket1600Weights = true
```

### `LegendreP2.Proofs.H25.LcmBuckets.bound`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBuckets.lean 第 33 行](WheelSquareBuckets.lean#L33)

```lean
theorem LcmBuckets.bound {a : Array ℤ} {xs : List ℕ} {total : ℕ}
    (receipt : LcmBuckets a xs total) (E : ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (hE : ∀ m : ℕ, |E m| ≤ B*m) :
    |lcmEvaluate E (lcmProducts xs xs a)| ≤ B*total
```

### `LegendreP2.Proofs.H25.lcmPrice_of_buckets`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBuckets.lean 第 55 行](WheelSquareBuckets.lean#L55)

```lean
theorem lcmPrice_of_buckets {a : Array ℤ} {xs : List ℕ} {N R C M T : ℕ}
    (receipt : LcmBuckets a xs N)
    (same : squareRadix id (R.log2+1) xs = squareRadix id (R.log2+1) (supportList R C))
    (upper : N ≤ (M*T)^2) : LcmPrice R C T M a
```

### `LegendreP2.Proofs.H25.squareCell_paid_withPhase`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareCell.lean 第 56 行](WheelSquareCell.lean#L56)

```lean
theorem squareCell_paid_withPhase (api : SelbergAPI) (d : SquareData) (facts : SquareFacts d)
    (M : ℕ) {r : BandRow} {b : ℚ} {e : AbelStep} {w : ℚ} (hb : r.hi = some b)
    (ok : squareCellCheck { d with momentMax := M } r b e w = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (phase : ∀ q : ℕ, 0 < q → 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2 →
      squarePhase r n q (gramSupport d.R d.C) ≤ (q:ℝ)/(4*r.delta*(2*n))*(M:ℝ)^2)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e
```

### `LegendreP2.Proofs.H25.squareCell_paid`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareCell.lean 第 148 行](WheelSquareCell.lean#L148)

```lean
theorem squareCell_paid (api : SelbergAPI) (d : SquareData) (facts : SquareFacts d)
    {r : BandRow} {b : ℚ} {e : AbelStep} {w : ℚ} (hb : r.hi = some b)
    (ok : squareCellCheck d r b e w = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e
```

### `LegendreP2.Proofs.H25.squareChunk_at`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareChunks.lean 第 12 行](WheelSquareChunks.lean#L12)

```lean
theorem squareChunk_at {p : ℕ → Bool} {size count : ℕ} (hs : 0 < size)
    (h : ∀ k < count, squareChunk p size k = true) {j : ℕ} (hj : j < size*count) :
    p j = true
```

### `LegendreP2.Proofs.H25.squareFromChunks`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareChunks.lean 第 36 行](WheelSquareChunks.lean#L36)

```lean
theorem squareFromChunks (d : SquareData) (D : ℕ) (v : Array ℕ)
    (count size : ℕ) (hD : 0 < D) (hs : 0 < size) (hr : d.R ≤ size*count)
    (hphi : ∀ k < count, squareChunk (phiAt d D v) size k = true)
    (hp : ∀ k < count, squareChunk (primeAt d D v) size k = true)
    (scalar : scalarAt d D v = true) : d.check = true
```

### `LegendreP2.Proofs.H25.squareAt_sound`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareFrozen.lean 第 17 行](WheelSquareFrozen.lean#L17)

```lean
theorem squareAt_sound (api : SelbergAPI) (i : Fin 38) (ds : List SquareData) (j k : ℕ) (w : ℚ)
    (checked : ds.all SquareData.check = true) (ok : squareAt i ds (j,k,w) = true) :
    ∃ c, (packedRow i).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow i).band.Contains (logX n) →
        singletonPaid (frozenRow i).band n (rowStep i c)
```

### `LegendreP2.Proofs.H25.squareRadix_perm`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareMerged.lean 第 69 行](WheelSquareMerged.lean#L69)

```lean
theorem squareRadix_perm {α : Type} (key : α → ℕ) (k : ℕ) (xs : List α) :
    (squareRadix key k xs).Perm xs
```

### `LegendreP2.Proofs.H25.lcmEvaluate_append`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareMerged.lean 第 92 行](WheelSquareMerged.lean#L92)

```lean
theorem lcmEvaluate_append (E : ℕ → ℝ) (x y : List (ℕ × ℤ)) :
    lcmEvaluate E (x++y) = lcmEvaluate E x + lcmEvaluate E y
```

### `LegendreP2.Proofs.H25.lcmProducts_eval`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareMerged.lean 第 95 行](WheelSquareMerged.lean#L95)

```lean
theorem lcmProducts_eval (E : ℕ → ℝ) (as bs : List ℕ) (a : Array ℤ) :
    lcmEvaluate E (lcmProducts as bs a) =
      (as.map fun i => (bs.map fun j => (weightValue a i:ℝ)*(weightValue a j:ℝ)*E (i.lcm j)).sum).sum
```

### `LegendreP2.Proofs.H25.lcmPriceTerms_sound`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareMerged.lean 第 139 行](WheelSquareMerged.lean#L139)

```lean
theorem lcmPriceTerms_sound (raw : List (ℕ × ℤ)) (E : ℕ → ℝ) (B : ℝ)
    (hE : ∀ m : ℕ, |E m| ≤ B*m) : |lcmEvaluate E raw| ≤ B*lcmPriceTerms raw
```

### `LegendreP2.Proofs.H25.squarePhase_of_lcmPrice`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareMerged.lean 第 147 行](WheelSquareMerged.lean#L147)

```lean
theorem squarePhase_of_lcmPrice (api : SelbergAPI) (R C T M : ℕ) (a : Array ℤ)
    (hc : integerWeightCheck R C T a = true)
    (price : LcmPrice R C T M a) (r : BandRow) (n q : ℕ)
    (hn : 0 < n) (hq : 0 < q) (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) :
    squarePhase r n q (gramSupport R C) ≤ (q:ℝ)/(4*r.delta*(2*n))*(M:ℝ)^2
```

### `LegendreP2.Proofs.H25.mergedSquare_phase`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareMerged.lean 第 191 行](WheelSquareMerged.lean#L191)

```lean
theorem mergedSquare_phase (api : SelbergAPI) (R C T M : ℕ) (a : Array ℤ)
    (hc : integerWeightCheck R C T a = true)
    (hm : mergedMomentCheck R C T M a = true) (r : BandRow) (n q : ℕ)
    (hn : 0 < n) (hq : 0 < q) (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) :
    squarePhase r n q (gramSupport R C) ≤ (q:ℝ)/(4*r.delta*(2*n))*(M:ℝ)^2
```

### `LegendreP2.Proofs.H25.squarePhaseSlabs_paid`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquarePhaseSlabs.lean 第 17 行](WheelSquarePhaseSlabs.lean#L17)

```lean
theorem squarePhaseSlabs_paid (api : SelbergAPI) (d : SquareData) (facts : SquareFacts d)
    (T M : ℕ) (a : Array ℤ) (weights : integerWeightCheck d.R d.C T a = true)
    (price : LcmPrice d.R d.C T M a) (depth : ℕ)
    {r : BandRow} {b : ℚ} {e : AbelStep} (hb : r.hi = some b)
    (ok : squarePhaseSlabs d M depth r b e = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q : ℝ) < (r.kernel n).y) :
    singletonPaid r n e
```

### `LegendreP2.Proofs.H25.squarePhaseSlabAt_paid`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquarePhaseSlabs.lean 第 43 行](WheelSquarePhaseSlabs.lean#L43)

```lean
theorem squarePhaseSlabAt_paid (api : SelbergAPI) (d : SquareData) (checked : d.check = true)
    (T M : ℕ) (a : Array ℤ) (weights : integerWeightCheck d.R d.C T a = true)
    (price : LcmPrice d.R d.C T M a) (depth : ℕ) (i : Fin 38) (j : ℕ)
    (ok : squarePhaseSlabAt d M depth i j = true) :
    ∃ c, (packedRow i).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow i).band.Contains (logX n) →
        singletonPaid (frozenRow i).band n (rowStep i c)
```

### `LegendreP2.Proofs.H25.squareCheck_raise`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareReuse.lean 第 8 行](WheelSquareReuse.lean#L8)

```lean
theorem squareCheck_raise {d : SquareData} {K : ℚ} (checked : d.check = true) (h : d.K ≤ K) :
    ({d with K := K} : SquareData).check = true
```

### `LegendreP2.Proofs.H25.squareDataChecked18`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareRow18.lean 第 23 行](WheelSquareRow18.lean#L23)

```lean
theorem squareDataChecked18 : squareData18.all SquareData.check = true
```

### `LegendreP2.Proofs.H25.squareCellsChecked18`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareRow18.lean 第 29 行](WheelSquareRow18.lean#L29)

```lean
theorem squareCellsChecked18 :
    squareCells18.all (squareAt 17 squareData18) = true
```

### `LegendreP2.Proofs.H25.squarePaid18`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareRow18.lean 第 32 行](WheelSquareRow18.lean#L32)

```lean
theorem squarePaid18 (j k : ℕ) (w : ℚ)
    (mem : (j,k,w) ∈ squareCells18) :
    ∃ c, (packedRow 17).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 17).band.Contains (logX n) →
        singletonPaid (frozenRow 17).band n (rowStep 17 c)
```

### `LegendreP2.Proofs.H25.squareDataChecked19`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareRow19.lean 第 50 行](WheelSquareRow19.lean#L50)

```lean
theorem squareDataChecked19 : squareData19.all SquareData.check = true
```

### `LegendreP2.Proofs.H25.squareCellsChecked19`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareRow19.lean 第 56 行](WheelSquareRow19.lean#L56)

```lean
theorem squareCellsChecked19 :
    squareCells19.all (squareAt 18 squareData19) = true
```

### `LegendreP2.Proofs.H25.squarePaid19`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareRow19.lean 第 59 行](WheelSquareRow19.lean#L59)

```lean
theorem squarePaid19 (j k : ℕ) (w : ℚ)
    (mem : (j,k,w) ∈ squareCells19) :
    ∃ c, (packedRow 18).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 18).band.Contains (logX n) →
        singletonPaid (frozenRow 18).band n (rowStep 18 c)
```

### `LegendreP2.Proofs.H25.squareDataChecked20`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareRow20.lean 第 16 行](WheelSquareRow20.lean#L16)

```lean
theorem squareDataChecked20 : squareData20.all SquareData.check = true
```

### `LegendreP2.Proofs.H25.squareCellsChecked20`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareRow20.lean 第 22 行](WheelSquareRow20.lean#L22)

```lean
theorem squareCellsChecked20 :
    squareCells20.all (squareAt 19 squareData20) = true
```

### `LegendreP2.Proofs.H25.squarePaid20`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareRow20.lean 第 25 行](WheelSquareRow20.lean#L25)

```lean
theorem squarePaid20 (j k : ℕ) (w : ℚ)
    (mem : (j,k,w) ∈ squareCells20) :
    ∃ c, (packedRow 19).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 19).band.Contains (logX n) →
        singletonPaid (frozenRow 19).band n (rowStep 19 c)
```

### `LegendreP2.Proofs.H25.scaledMass_eq`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareScaled.lean 第 57 行](WheelSquareScaled.lean#L57)

```lean
theorem scaledMass_eq (d : SquareData) (D : ℕ) (v : Array ℕ)
    (hphi : scaledPhiCheck d D v = true) (p : ℕ) :
    (intPrimeMass d.R v p : ℚ)/D = ∑ i ∈ (squareSupport d.R d.C).filter (p ∣ ·), squareInvPhi i
```

### `LegendreP2.Proofs.H25.scaledSupport_sound`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareScaled.lean 第 95 行](WheelSquareScaled.lean#L95)

```lean
theorem scaledSupport_sound (d : SquareData) (D : ℕ) (v : Array ℕ)
    (hphi : scaledPhiCheck d D v = true) (ok : scaledSupportCheck d D v = true) :
    d.check = true
```

### `LegendreP2.Proofs.H25.signedRow36Cell934PriceTest`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareSignedRow36.lean 第 13 行](WheelSquareSignedRow36.lean#L13)

```lean
theorem signedRow36Cell934PriceTest : squarePhaseSlabAt signedRow36Cell934Data 100262 5 35 934 = true
```

### `LegendreP2.Proofs.H25.signedRow36Cell934_of_support`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareSignedRow36.lean 第 16 行](WheelSquareSignedRow36.lean#L16)

```lean
theorem signedRow36Cell934_of_support (valid : signedRow36Cell934Data.check = true) {T : ℕ} {a : Array ℤ}
    (weights : integerWeightCheck 1400 1400 T a = true) (phase : LcmPrice 1400 1400 T 100262 a) :
    ∃ c, (packedRow 35).codes[934]? = some c ∧ ∀ n : ℕ, 1 ≤ n →
      (frozenRow 35).band.Contains (logX n) →
      singletonPaid (frozenRow 35).band n (rowStep 35 c)
```

### `LegendreP2.Proofs.H25.signedRow38Cell974PriceTest`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareSignedRow38.lean 第 13 行](WheelSquareSignedRow38.lean#L13)

```lean
theorem signedRow38Cell974PriceTest : squarePhaseSlabAt signedRow38Cell974Data 129170 5 37 974 = true
```

### `LegendreP2.Proofs.H25.signedRow38Cell974_of_support`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareSignedRow38.lean 第 16 行](WheelSquareSignedRow38.lean#L16)

```lean
theorem signedRow38Cell974_of_support (valid : signedRow38Cell974Data.check = true) {T : ℕ} {a : Array ℤ}
    (weights : integerWeightCheck 1600 1600 T a = true) (phase : LcmPrice 1600 1600 T 129170 a) :
    ∃ c, (packedRow 37).codes[974]? = some c ∧ ∀ n : ℕ, 1 ≤ n →
      (frozenRow 37).band.Contains (logX n) →
      singletonPaid (frozenRow 37).band n (rowStep 37 c)
```

### `LegendreP2.Proofs.H25.signedRow38Cell975PriceTest`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareSignedRow38.lean 第 25 行](WheelSquareSignedRow38.lean#L25)

```lean
theorem signedRow38Cell975PriceTest : squarePhaseSlabAt signedRow38Cell975Data 129170 5 37 975 = true
```

### `LegendreP2.Proofs.H25.signedRow38Cell975_of_support`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareSignedRow38.lean 第 28 行](WheelSquareSignedRow38.lean#L28)

```lean
theorem signedRow38Cell975_of_support (valid : signedRow38Cell975Data.check = true) {T : ℕ} {a : Array ℤ}
    (weights : integerWeightCheck 1600 1600 T a = true) (phase : LcmPrice 1600 1600 T 129170 a) :
    ∃ c, (packedRow 37).codes[975]? = some c ∧ ∀ n : ℕ, 1 ≤ n →
      (frozenRow 37).band.Contains (logX n) →
      singletonPaid (frozenRow 37).band n (rowStep 37 c)
```

### `LegendreP2.Proofs.H25.signedRow38Cell976PriceTest`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareSignedRow38.lean 第 37 行](WheelSquareSignedRow38.lean#L37)

```lean
theorem signedRow38Cell976PriceTest : squarePhaseSlabAt signedRow38Cell976Data 129170 5 37 976 = true
```

### `LegendreP2.Proofs.H25.signedRow38Cell976_of_support`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareSignedRow38.lean 第 40 行](WheelSquareSignedRow38.lean#L40)

```lean
theorem signedRow38Cell976_of_support (valid : signedRow38Cell976Data.check = true) {T : ℕ} {a : Array ℤ}
    (weights : integerWeightCheck 1600 1600 T a = true) (phase : LcmPrice 1600 1600 T 129170 a) :
    ∃ c, (packedRow 37).codes[976]? = some c ∧ ∀ n : ℕ, 1 ≤ n →
      (frozenRow 37).band.Contains (logX n) →
      singletonPaid (frozenRow 37).band n (rowStep 37 c)
```

### `LegendreP2.Proofs.H25.squareSingleton`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareSingleton.lean 第 11 行](WheelSquareSingleton.lean#L11)

```lean
theorem squareSingleton : type_of% joint_singleton
```

### `LegendreP2.Proofs.H25.squareSupport_eq`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareSupport.lean 第 13 行](WheelSquareSupport.lean#L13)

```lean
theorem squareSupport_eq (R C : ℕ) : gramSupport R C = squareSupport R C
```

### `LegendreP2.Proofs.H25.SquareData.sound`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareSupport.lean 第 98 行](WheelSquareSupport.lean#L98)

```lean
theorem SquareData.sound (d : SquareData) (ok : d.check = true) : SquareFacts d
```

### `LegendreP2.Proofs.H25.integerWeight_of_scaled`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareWeight.lean 第 20 行](WheelSquareWeight.lean#L20)

```lean
theorem integerWeight_of_scaled (d : SquareData) (D T : ℕ) (v : Array ℕ) (a : Array ℤ)
    (phi : scaledPhiCheck d D v = true) (hT : 0 < T) (sumWeights : intPrimeMass d.R v 1 = T)
    (weights : ∀ i < d.R, weightAt d v a i = true) :
    integerWeightCheck d.R d.C T a = true
```

### `LegendreP2.Proofs.H25.paidIndex_of_wheel`

命名空间 `LegendreP2.Proofs.H25`。[WorkOrders.lean 第 11 行](WorkOrders.lean#L11)

```lean
theorem paidIndex_of_wheel {i : Fin 38} {j c : ℕ}
    (idx : (packedRow i).codes[j]? = some c)
    (job : WheelCountJob (frozenRow i).band (rowStep i c)) : PaidIndex i j
```

### `LegendreP2.Proofs.H25.paidIndex_of_phasePrices`

命名空间 `LegendreP2.Proofs.H25`。[WorkOrders.lean 第 22 行](WorkOrders.lean#L22)

```lean
theorem paidIndex_of_phasePrices {i : Fin 38} {j c : ℕ} {a b : ℚ}
    (idx : (packedRow i).codes[j]? = some c) (method : recipeNumber c ≠ 0)
    (radii : (packedRow i).squareRadii c = some (a,b)) (t : PhasePrices)
    (errors : PhaseErrorJob (frozenRow i).band (rowStep i c) a b t)
    (pairs : PairCountJob (frozenRow i).band (rowStep i c) a b t)
    (budget : PhaseBudgetJob (frozenRow i).band (rowStep i c) a b t) : PaidIndex i j
```
