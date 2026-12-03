import LegendreP2.Proofs.H25.FutureHybrid38Root
import LegendreP2.Proofs.G23.Marked

/-! S9 §4, L7. Disjoint marked-prime buckets, integer reciprocal credits,
and the extended divisor sieve for the same actual square window. -/
namespace LegendreP2.Proofs.H25.HybridMarkedA
open LegendreP2.Skeleton LegendreP2.Proofs.G25 LegendreP2.Proofs.G23 LegendreP2.Proofs.H23
open HybridPrefixA (At endpoint primeBlock mem_primeBlock nodup_primeBlock)
open Finset
noncomputable section

structure Segment where
  first : ℕ
  last : ℕ
  amount : ℕ
  deriving DecidableEq, Inhabited

def reciprocal (a b : ℕ) : ℕ :=
  ((primeBlock a b).map fun p => 1000000000 / p).sum

def Segment.Valid (s : Segment) : Prop := s.amount = reciprocal s.first (s.last+1)

private def mask32 : ℕ := 0x835592797aa0
private def mask1024 : ℕ := 0x74098762958673e10b3222da2e2b0e12a5fc908558d741fc31697c1bd63109f4e9457a556528777ecb3ed6988aa7b6f74a7ffe673a08714f29d038ac3e0e48d12128b0b88cbc6748b1a503c4e4c23a81cb8adb77b3f0b8d42ecf5f5fc09d19263fdffd8bd556177c02523b58416f4f504fa036ad382d32e50782542301284baa4ed53d351b4e698572b28c7b89a485c2f6d78599c5b438bb126a5a8ed68af80ff5aa08575bcd7d3db3155b5f422305d146b8ea3fa66dacfc00

private theorem mask32_eq : mask32 = LegendreP2.Primes.divisorMask 32 := by decide +kernel
private theorem mask1024_eq : mask1024 = LegendreP2.Primes.divisorMask 1024 := by decide +kernel

def fastRecip (a b : ℕ) : ℕ :=
  (((List.range' a (b-a)).filter fun p =>
      if p ≤ 1024 then LegendreP2.Primes.blockPrime 32 mask32 p
      else LegendreP2.Primes.blockPrime 1024 mask1024 p).map fun p => 1000000000/p).sum

theorem fastRecip_eq (a b : ℕ) : fastRecip a b = reciprocal a b := by
  unfold fastRecip reciprocal primeBlock
  congr 2
  apply List.filter_congr
  intro p _
  by_cases h : p ≤ 1024
  · simp only [if_pos h,mask32_eq]
    apply Bool.eq_iff_iff.mpr
    rw [LegendreP2.Primes.blockPrime_correct (by decide : 1 ≤ 32) (by omega),
      LegendreP2.Primes.blockPrime_correct (by decide : 1 ≤ 1024) (by omega)]
  · simp only [if_neg h,mask1024_eq]

theorem recip_join {a b c h1 h2 : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : reciprocal a b = h1) (h' : reciprocal b c = h2) :
    reciprocal a c = h1+h2 := by
  have eq : List.range' a (c-a) = List.range' a (b-a) ++ List.range' b (c-b) := by
    simpa only [show a+(b-a)=b by omega,show b-a+(c-b)=c-a by omega] using
      (List.range'_append_1 (s := a) (m := b-a) (n := c-b)).symm
  rw [← h,← h']
  simp only [reciprocal,primeBlock,eq,List.filter_append,List.map_append,List.sum_append]

structure PricedBucket extends MarkBucket where
  k : ℕ
  den : ℕ
  amount : ℕ

def PricedBucket.segment (b : PricedBucket) : Segment := ⟨b.first,b.last,b.amount⟩
def PricedBucket.credit (b : PricedBucket) : ℚ :=
  (b.w * (b.den : ℚ) / 1000000000000) *
    ((b.amount : ℚ) / 1000000000)

def credits (bs : List PricedBucket) : ℚ := (bs.map PricedBucket.credit).sum

private def PricedBucket.primes (b : PricedBucket) : Finset ℕ :=
  (primeBlock b.first (b.last + 1)).toFinset

private def selected (bs : List PricedBucket) : Finset ℕ :=
  (bs.flatMap (fun b => primeBlock b.first (b.last + 1))).toFinset

private theorem mem_selected {bs : List PricedBucket} {p : ℕ} :
    p ∈ selected bs ↔ ∃ b ∈ bs, p ∈ primeBlock b.first (b.last + 1) := by
  simp [selected]

private theorem bucket_sum {H : ℝ} (hH : 0 ≤ H) (bs : List PricedBucket)
    (f : ℕ → ℝ)
    (ho : bs.Pairwise (fun a b => a.last < b.first))
    (hcheck : ∀ b ∈ bs, b.last + 1 ≤ 1048576 ∧ 0 ≤ b.w)
    (hrcp : ∀ b ∈ bs, b.segment.Valid)
    (hf : ∀ b ∈ bs, ∀ p ∈ primeBlock b.first (b.last + 1),
      (b.w : ℝ) * (H / p * ((b.den : ℝ) / 1000000000000)) ≤ f p) :
    H * (credits bs : ℝ) ≤ ∑ p ∈ selected bs, f p := by
  induction bs with
  | nil => simp [credits, selected]
  | cons b bs ih =>
    have ⟨hord,htail⟩ := List.pairwise_cons.mp ho
    have ⟨hcap,hw⟩ := hcheck b (by simp)
    have hwR : 0 ≤ (b.w : ℝ) := Rat.cast_nonneg.mpr hw
    have tail := ih htail (fun c hc => hcheck c (by simp [hc]))
      (fun c hc => hrcp c (by simp [hc])) (fun c hc => hf c (by simp [hc]))
    have disj : Disjoint b.primes (selected bs) := by
      apply Finset.disjoint_left.mpr
      intro p hp hq
      have hp' := (mem_primeBlock hcap).mp (List.mem_toFinset.mp hp)
      obtain ⟨c,hc,hpc⟩ := mem_selected.mp hq
      have hc' := (mem_primeBlock (hcheck c (by simp [hc])).1).mp hpc
      have := hord c hc
      omega
    have hhead : H * (b.credit : ℝ) ≤ ∑ p ∈ b.primes, f p := by
      let K : ℝ := H * (b.w : ℝ) * (b.den : ℝ) / 1000000000000
      have hK : 0 ≤ K := by dsimp [K]; positivity
      have eq : H * (b.credit : ℝ) =
          ∑ p ∈ b.primes, K * (((1000000000 / p : ℕ) : ℝ) / 1000000000) := by
        unfold PricedBucket.credit PricedBucket.primes
        have eqAmt : b.amount = ((primeBlock b.first (b.last+1)).map fun p => 1000000000 / p).sum := hrcp b (by simp)
        rw [eqAmt, ← List.sum_toFinset (fun p : ℕ => (1000000000 / p : ℕ))
          (nodup_primeBlock b.first (b.last + 1))]
        push_cast
        simp only [K, ← Finset.mul_sum, ← Finset.sum_div]
        ring
      rw [eq]
      apply Finset.sum_le_sum
      intro p hp
      have hm := List.mem_toFinset.mp hp
      have hpos : 0 < (p : ℝ) := by exact_mod_cast ((mem_primeBlock hcap).mp hm).2.2.pos
      have hr : ((1000000000 / p : ℕ) : ℝ) / 1000000000 ≤ 1 / (p : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hpos]
        simpa only [one_mul] using
          (show ((1000000000 / p : ℕ) : ℝ) * p ≤ 1000000000 by
            exact_mod_cast Nat.div_mul_le_self 1000000000 p)
      refine (mul_le_mul_of_nonneg_left hr hK).trans ?_
      have h := hf b (by simp) p hm
      convert h using 1 <;> dsimp [K] <;> ring
    have hsel : selected (b :: bs) = b.primes ∪ selected bs := by
      ext p
      simp [selected, PricedBucket.primes]
    rw [hsel, Finset.sum_union disj]
    simpa only [credits, List.map_cons, List.sum_cons, Rat.cast_add, mul_add] using
      add_le_add hhead tail

theorem buckets_lower {i : Fin 7} {s : Slab} {prec n : ℕ} {H : ℝ}
    (bs : List PricedBucket) (hs : s.Valid (hybridRow i).band prec) (hL : s.Bounds n)
    (hc : (hybridRow i).band.Contains (logX n)) (hH : 0 ≤ H)
    (ho : bs.Pairwise (fun a b => a.last < b.first))
    (hb : ∀ b ∈ bs, b.toMarkBucket.Valid (hybridRow i).band s prec ∧ b.last + 1 ≤ 1048576)
    (hrcp : ∀ b ∈ bs, b.segment.Valid)
    (hm : ∀ b ∈ bs, ∀ p ∈ primeBlock b.first (b.last + 1),
      H / (p : ℝ) * ((b.den : ℝ) / 1000000000000) ≤
        weightedTotal n (hybridRow i).band.delta (divisorTarget p ((hybridRow i).band.kernel n).Z)) :
    H * (credits bs : ℝ) ≤
      weightedTotal n (hybridRow i).band.delta (markedPart ((hybridRow i).band.kernel n)) := by
  let r := (hybridRow i).band
  let k := r.kernel n
  let mass (p : ℕ) := weightedTotal n r.delta (divisorTarget p k.Z)
  have geo (b : PricedBucket) (hb' : b ∈ bs) (p : ℕ) (hp : p ∈ primeBlock b.first (b.last+1)) :
      p.Prime ∧ k.z ≤ (p : ℝ) ∧ (p : ℝ) < k.Z ∧ 0 ≤ (b.w : ℝ) ∧ (b.w : ℝ) ≤ k.w p := by
    obtain ⟨hlo, hhi, hpr⟩ := (mem_primeBlock (hb b hb').2).mp hp
    exact mark_bucket_sound hs (hb b hb').1 hL hpr hlo (by omega)
  have realWeight (p : ℕ) (hp : p ∈ selected bs) : p.Prime ∧ k.z ≤ (p : ℝ) ∧ (p : ℝ) < k.Z := by
    obtain ⟨b,hb',hp'⟩ := mem_selected.mp hp
    obtain ⟨h1,h2,h3,_⟩ := geo b hb' p hp'
    exact ⟨h1,h2,h3⟩
  apply le_trans _ (marked_subsum_lower n r.delta k (selected bs) k.w mass realWeight
    (low_weight_nonneg _ (List.getElem_mem ..) _ hc)
    (fun p hp => ⟨low_weight_nonneg _ (List.getElem_mem ..) _ hc _ (realWeight p hp).2.1, le_rfl⟩)
    (fun _ _ => le_rfl))
  apply bucket_sum hH bs _ ho
  · exact fun b h => ⟨(hb b h).2, (hb b h).1.2.2.2.2.1⟩
  · exact hrcp
  · intro b h p hp
    obtain ⟨_,_,_,h0,h1⟩ := geo b h p hp
    exact mul_le_mul h1 (hm b h p hp) (by positivity) (h0.trans h1)



structure Bin where
  slab : Slab
  z : ℕ
  bs : List PricedBucket

instance : Inhabited Bin := ⟨⟨⟨0,0,0,0⟩,0,[]⟩⟩

def Bin.Check (t : Bin) (i : Fin 7) : Prop :=
  let r := (hybridRow i).band
  let x := hybridPrices i
  t.slab.Valid r 16 ∧ 1/5 ≤ r.delta ∧ r.delta ≤ 1/2 ∧
    t.bs.Pairwise (fun a b => a.last < b.first) ∧
    (∀ b ∈ t.bs, b.toMarkBucket.Valid r t.slab 16 ∧ b.last+1 ≤ 1048576 ∧
      b.k < 104 ∧ (2:ℚ)^b.k*b.last ≤ ((1-r.delta)*(2*t.slab.nMin))*32 ∧
      b.den = ((endpoint t.z)[b.k]!).lo) ∧
    x.markedMain-x.markedFee ≤ r.tau*t.slab.lo*credits t.bs

instance (t : Bin) (i : Fin 7) : Decidable (t.Check i) := by
  unfold Bin.Check
  dsimp only
  infer_instance

def Bin.Covers (t : Bin) (i : Fin 7) (j : Fin (hybridCount i)) : Prop :=
  t.slab.lo ≤ hybridLeft i j.val ∧ hybridLeft i (j.val+1) ≤ t.slab.hi

instance (t : Bin) (i : Fin 7) (j : Fin (hybridCount i)) : Decidable (t.Covers i j) := by
  unfold Bin.Covers
  infer_instance

theorem marked_sound {t : Bin} {i : Fin 7} {j : Fin (hybridCount i)}
    (h : t.Check i) (hs : At t.slab.top t.z) (hj : t.Covers i j)
    (hrcp : ∀ b ∈ t.bs, b.segment.Valid) : HybridCellBound i j .marked := by
  let r := (hybridRow i).band
  obtain ⟨hg,hδ0,hδ1,hord,hb,hprice⟩ := h
  have hδ : (1/5:ℝ) ≤ (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2 := by
    have left := (Rat.cast_le (K := ℝ)).mpr hδ0
    have right := (Rat.cast_le (K := ℝ)).mpr hδ1
    push_cast at left right
    exact ⟨left,right⟩
  intro n hn hc hcell
  have hL : t.slab.Bounds n :=
    ⟨(Rat.cast_le.mpr hj.1).trans hcell.1,hcell.2.trans (Rat.cast_le.mpr hj.2)⟩
  obtain ⟨hz,hnMin⟩ := slab_bounds hg hn hL
  have hd : 0 ≤ 1-(r.delta:ℝ) := by linarith only [hδ.2]
  have hH : 0 ≤ windowMass r n := mul_nonneg hd (by positivity)
  have hcredit : 0 ≤ credits t.bs := by
    unfold credits
    apply List.sum_nonneg
    intro x hx
    obtain ⟨b,hm,rfl⟩ := List.mem_map.mp hx
    have hw := (hb b hm).1.2.2.2.2.1
    unfold PricedBucket.credit
    positivity
  change r.unitMass n * (((hybridPrices i).markedMain-(hybridPrices i).markedFee : ℚ) : ℝ) ≤
    weightedTotal n r.delta (markedPart (r.kernel n))
  apply le_trans (normalize_price hH hg.2.1 hg.1 hL hcredit hprice)
  apply buckets_lower t.bs hg hL hc hH hord (fun b h => ⟨(hb b h).1,(hb b h).2.1⟩) hrcp
  intro b hm p hp
  obtain ⟨_,ht,hk,hdc,he⟩ := hb b hm
  obtain ⟨_,hu,hpr⟩ := (mem_primeBlock ht).mp hp
  rw [he]
  apply HybridPrefixA.sieve_lower hs n p b.k r.delta (r.kernel n).Z hn hpr.pos hδ hk _ hz
  have hcap := (Rat.cast_le (K := ℝ)).mpr hdc
  push_cast at hcap
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega : p ≤ b.last)) (by positivity)).trans
    (hcap.trans (by gcongr))

end
end LegendreP2.Proofs.H25.HybridMarkedA


/-! S9 §4, L7. Marked lower sum over disjoint geometric prime bands in row 38. -/
namespace LegendreP2.Proofs.H25.FutureHybrid38Marked
open HybridMarkedA HybridPrefixA
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

abbrev row : Fin 7 := 6

def segments : List Segment := [
  ⟨130,138,14932857⟩, ⟨139,147,7194244⟩, ⟨148,157,19703351⟩, ⟨158,167,12122992⟩,
  ⟨168,178,5780346⟩, ⟨179,190,11111453⟩, ⟨191,202,20518216⟩, ⟨203,215,4739336⟩,
  ⟨216,229,13256402⟩, ⟨230,244,12625322⟩, ⟨245,260,7875113⟩, ⟨261,277,14819897⟩,
  ⟨278,295,10505255⟩, ⟨296,314,9667650⟩, ⟨315,334,6175722⟩, ⟨335,355,11547393⟩,
  ⟨356,378,8191275⟩, ⟨379,402,12832838⟩, ⟨403,428,7206917⟩, ⟨429,455,11392064⟩,
  ⟨456,484,10746216⟩, ⟨485,515,10046762⟩, ⟨516,548,7508011⟩, ⟨549,583,8813414⟩,
  ⟨584,620,13238279⟩, ⟨621,659,9294495⟩, ⟨660,701,8813686⟩, ⟨702,745,8240102⟩,
  ⟨746,792,7831319⟩, ⟨793,842,9764291⟩, ⟨843,895,9197305⟩, ⟨896,951,7550694⟩,
  ⟨952,1011,8157313⟩, ⟨1012,1075,10571855⟩, ⟨1076,1143,8142839⟩, ⟨1144,1215,7634388⟩,
  ⟨1216,1291,9563453⟩, ⟨1292,1372,6807230⟩, ⟨1373,1458,8441521⟩, ⟨1459,1550,8660967⟩,
  ⟨1551,1647,9399668⟩, ⟨1648,1750,7642788⟩, ⟨1751,1860,6124661⟩, ⟨1861,1977,7876518⟩,
  ⟨1978,2101,9330293⟩, ⟨2102,2233,6482880⟩, ⟨2234,2373,8699216⟩, ⟨2374,2522,7399808⟩,
  ⟨2523,2680,7297359⟩, ⟨2681,2848,9079288⟩, ⟨2849,3027,7150676⟩, ⟨3028,3217,6716808⟩,
  ⟨3218,3419,7530607⟩, ⟨3420,3633,7923847⟩, ⟨3634,3861,7207710⟩, ⟨3862,4103,7535294⟩,
  ⟨4104,4360,7090181⟩, ⟨4361,4633,6456456⟩, ⟨4634,4923,6932310⟩, ⟨4924,5231,7507207⟩,
  ⟨5232,5558,7034912⟩, ⟨5559,5906,7663692⟩, ⟨5907,6276,6383141⟩, ⟨6277,6669,6659002⟩,
  ⟨6670,7086,7276307⟩, ⟨7087,7529,6151485⟩, ⟨7530,8000,6845749⟩, ⟨8001,8501,6431806⟩,
  ⟨8502,9033,7075653⟩, ⟨9034,9598,6660652⟩, ⟨9599,10198,6875596⟩, ⟨10199,10836,6093279⟩,
  ⟨10837,11514,6447698⟩, ⟨11515,12234,6144689⟩, ⟨12235,12999,6823885⟩, ⟨13000,13812,6415597⟩,
  ⟨13813,14676,5964046⟩, ⟨14677,15594,6612315⟩, ⟨15595,16569,6227285⟩, ⟨16570,17605,6198442⟩,
  ⟨17606,18706,6117740⟩, ⟨18707,19876,5851391⟩, ⟨19877,21119,6104226⟩, ⟨21120,22439,6250260⟩,
  ⟨22440,23842,6180610⟩, ⟨23843,25333,5741168⟩, ⟨25334,26917,6086417⟩, ⟨26918,28600,5762349⟩,
  ⟨28601,30388,5772811⟩, ⟨30389,32288,5716386⟩, ⟨32289,34307,6164221⟩, ⟨34308,36452,5574191⟩,
  ⟨36453,38731,5833645⟩, ⟨38732,41152,5611517⟩, ⟨41153,43725,5874708⟩, ⟨43726,46458,5480847⟩,
  ⟨46459,49362,5594820⟩, ⟨49363,52448,5622968⟩, ⟨52449,55727,5548835⟩, ⟨55728,59210,5762217⟩,
  ⟨59211,62911,5292861⟩, ⟨62912,66843,5398212⟩, ⟨66844,71021,5428012⟩, ⟨71022,75460,5464445⟩,
  ⟨75461,80177,5359944⟩, ⟨80178,85189,5350363⟩, ⟨85190,90514,5338338⟩, ⟨90515,96172,5378199⟩,
  ⟨96173,102183,5251786⟩, ⟨102184,108570,5134336⟩, ⟨108571,115356,5164286⟩, ⟨115357,122566,5253404⟩,
  ⟨122567,130227,5142999⟩, ⟨130228,138367,5153245⟩, ⟨138368,147015,5055145⟩, ⟨147016,156204,5147221⟩,
  ⟨156205,165967,4967828⟩, ⟨165968,176340,4978297⟩, ⟨176341,187362,5092860⟩, ⟨187363,199073,4979105⟩,
  ⟨199074,211516,4986005⟩, ⟨211517,224736,4872505⟩, ⟨224737,238783,4856905⟩, ⟨238784,253707,4915449⟩,
  ⟨253708,269564,4884028⟩, ⟨269565,286412,4792663⟩, ⟨286413,304313,4750110⟩, ⟨304314,323333,4850596⟩,
  ⟨323334,343542,4779502⟩, ⟨343543,365014,4743722⟩, ⟨365015,387828,4662916⟩, ⟨387829,412068,4701910⟩,
  ⟨412069,437823,4713033⟩, ⟨437824,465187,4609396⟩, ⟨465188,494262,4642944⟩, ⟨494263,525154,4636557⟩,
  ⟨525155,557977,4558027⟩, ⟨557978,592851,4583020⟩, ⟨592852,629905,4543484⟩, ⟨629906,669275,4493573⟩,
  ⟨669276,711105,4549097⟩, ⟨711106,755550,4453301⟩, ⟨755551,802772,4489033⟩]

private theorem v130_139 : reciprocal 130 139 = 14932857 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v139_148 : reciprocal 139 148 = 7194244 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v148_158 : reciprocal 148 158 = 19703351 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v158_168 : reciprocal 158 168 = 12122992 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v168_179 : reciprocal 168 179 = 5780346 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v179_191 : reciprocal 179 191 = 11111453 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v191_203 : reciprocal 191 203 = 20518216 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v203_216 : reciprocal 203 216 = 4739336 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v216_230 : reciprocal 216 230 = 13256402 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v230_245 : reciprocal 230 245 = 12625322 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v245_261 : reciprocal 245 261 = 7875113 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v261_278 : reciprocal 261 278 = 14819897 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v278_296 : reciprocal 278 296 = 10505255 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v296_315 : reciprocal 296 315 = 9667650 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v315_335 : reciprocal 315 335 = 6175722 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v335_356 : reciprocal 335 356 = 11547393 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v356_379 : reciprocal 356 379 = 8191275 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v379_403 : reciprocal 379 403 = 12832838 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v403_429 : reciprocal 403 429 = 7206917 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v429_456 : reciprocal 429 456 = 11392064 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v456_485 : reciprocal 456 485 = 10746216 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v485_516 : reciprocal 485 516 = 10046762 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v516_549 : reciprocal 516 549 = 7508011 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v549_584 : reciprocal 549 584 = 8813414 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v584_621 : reciprocal 584 621 = 13238279 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v621_660 : reciprocal 621 660 = 9294495 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v660_702 : reciprocal 660 702 = 8813686 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v702_746 : reciprocal 702 746 = 8240102 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v746_793 : reciprocal 746 793 = 7831319 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v793_843 : reciprocal 793 843 = 9764291 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v843_896 : reciprocal 843 896 = 9197305 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v896_952 : reciprocal 896 952 = 7550694 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v952_1012 : reciprocal 952 1012 = 8157313 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v1012_1076 : reciprocal 1012 1076 = 10571855 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v1076_1144 : reciprocal 1076 1144 = 8142839 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v1144_1216 : reciprocal 1144 1216 = 7634388 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v1216_1292 : reciprocal 1216 1292 = 9563453 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v1292_1373 : reciprocal 1292 1373 = 6807230 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v1373_1459 : reciprocal 1373 1459 = 8441521 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v1459_1551 : reciprocal 1459 1551 = 8660967 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v1551_1648 : reciprocal 1551 1648 = 9399668 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v1648_1751 : reciprocal 1648 1751 = 7642788 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v1751_1861 : reciprocal 1751 1861 = 6124661 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v1861_1978 : reciprocal 1861 1978 = 7876518 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v1978_2102 : reciprocal 1978 2102 = 9330293 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v2102_2234 : reciprocal 2102 2234 = 6482880 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v2234_2374 : reciprocal 2234 2374 = 8699216 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v2374_2523 : reciprocal 2374 2523 = 7399808 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v2523_2681 : reciprocal 2523 2681 = 7297359 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v2681_2849 : reciprocal 2681 2849 = 9079288 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v2849_3028 : reciprocal 2849 3028 = 7150676 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v3028_3218 : reciprocal 3028 3218 = 6716808 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v3218_3420 : reciprocal 3218 3420 = 7530607 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v3420_3634 : reciprocal 3420 3634 = 7923847 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v3634_3862 : reciprocal 3634 3862 = 7207710 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v3862_4104 : reciprocal 3862 4104 = 7535294 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v4104_4361 : reciprocal 4104 4361 = 7090181 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v4361_4634 : reciprocal 4361 4634 = 6456456 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v4634_4924 : reciprocal 4634 4924 = 6932310 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v4924_5232 : reciprocal 4924 5232 = 7507207 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v5232_5559 : reciprocal 5232 5559 = 7034912 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v5559_5907 : reciprocal 5559 5907 = 7663692 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v5907_6277 : reciprocal 5907 6277 = 6383141 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v6277_6670 : reciprocal 6277 6670 = 6659002 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v6670_7087 : reciprocal 6670 7087 = 7276307 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v7087_7530 : reciprocal 7087 7530 = 6151485 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v7530_8001 : reciprocal 7530 8001 = 6845749 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v8001_8502 : reciprocal 8001 8502 = 6431806 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v8502_9034 : reciprocal 8502 9034 = 7075653 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v9034_9599 : reciprocal 9034 9599 = 6660652 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v9599_10199 : reciprocal 9599 10199 = 6875596 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v10199_10837 : reciprocal 10199 10837 = 6093279 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v10837_11515 : reciprocal 10837 11515 = 6447698 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v11515_12235 : reciprocal 11515 12235 = 6144689 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v12235_13000 : reciprocal 12235 13000 = 6823885 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v13000_13813 : reciprocal 13000 13813 = 6415597 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v13813_14677 : reciprocal 13813 14677 = 5964046 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v14677_15595 : reciprocal 14677 15595 = 6612315 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v15595_16570 : reciprocal 15595 16570 = 6227285 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v16570_17606 : reciprocal 16570 17606 = 6198442 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v17606_18707 : reciprocal 17606 18707 = 6117740 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v18707_19877 : reciprocal 18707 19877 = 5851391 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v19877_21120 : reciprocal 19877 21120 = 6104226 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v21120_22440 : reciprocal 21120 22440 = 6250260 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v22440_23843 : reciprocal 22440 23843 = 6180610 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v23843_25334 : reciprocal 23843 25334 = 5741168 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v25334_26126 : reciprocal 25334 26126 = 3070578 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v26126_26918 : reciprocal 26126 26918 = 3015839 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v25334_26918 : reciprocal 25334 26918 = 6086417 :=
  recip_join (by decide) (by decide) v25334_26126 v26126_26918

private theorem v26918_27759 : reciprocal 26918 27759 = 2780344 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v27759_28601 : reciprocal 27759 28601 = 2982005 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v26918_28601 : reciprocal 26918 28601 = 5762349 :=
  recip_join (by decide) (by decide) v26918_27759 v27759_28601

private theorem v28601_29495 : reciprocal 28601 29495 = 3134830 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v29495_30389 : reciprocal 29495 30389 = 2637981 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v28601_30389 : reciprocal 28601 30389 = 5772811 :=
  recip_join (by decide) (by decide) v28601_29495 v29495_30389

private theorem v30389_31339 : reciprocal 30389 31339 = 3140244 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v31339_32289 : reciprocal 31339 32289 = 2576142 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v30389_32289 : reciprocal 30389 32289 = 5716386 :=
  recip_join (by decide) (by decide) v30389_31339 v31339_32289

private theorem v32289_33298 : reciprocal 32289 33298 = 3144578 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v33298_34308 : reciprocal 33298 34308 = 3019643 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v32289_34308 : reciprocal 32289 34308 = 6164221 :=
  recip_join (by decide) (by decide) v32289_33298 v33298_34308

private theorem v34308_35380 : reciprocal 34308 35380 = 2900159 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v35380_36453 : reciprocal 35380 36453 = 2674032 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v34308_36453 : reciprocal 34308 36453 = 5574191 :=
  recip_join (by decide) (by decide) v34308_35380 v35380_36453

private theorem v36453_37592 : reciprocal 36453 37592 = 3241544 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v37592_38732 : reciprocal 37592 38732 = 2592101 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v36453_38732 : reciprocal 36453 38732 = 5833645 :=
  recip_join (by decide) (by decide) v36453_37592 v37592_38732

private theorem v38732_39942 : reciprocal 38732 39942 = 2948748 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v39942_41153 : reciprocal 39942 41153 = 2662769 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v38732_41153 : reciprocal 38732 41153 = 5611517 :=
  recip_join (by decide) (by decide) v38732_39942 v39942_41153

private theorem v41153_42439 : reciprocal 41153 42439 = 3133896 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v42439_43726 : reciprocal 42439 43726 = 2740812 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v41153_43726 : reciprocal 41153 43726 = 5874708 :=
  recip_join (by decide) (by decide) v41153_42439 v42439_43726

private theorem v43726_45092 : reciprocal 43726 45092 = 2837459 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v45092_46459 : reciprocal 45092 46459 = 2643388 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v43726_46459 : reciprocal 43726 46459 = 5480847 :=
  recip_join (by decide) (by decide) v43726_45092 v45092_46459

private theorem v46459_47911 : reciprocal 46459 47911 = 2839751 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v47911_49363 : reciprocal 47911 49363 = 2755069 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v46459_49363 : reciprocal 46459 49363 = 5594820 :=
  recip_join (by decide) (by decide) v46459_47911 v47911_49363

private theorem v49363_50134 : reciprocal 49363 50134 = 1587768 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v50134_50906 : reciprocal 50134 50906 = 1266841 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v49363_50906 : reciprocal 49363 50906 = 2854609 :=
  recip_join (by decide) (by decide) v49363_50134 v50134_50906

private theorem v50906_51677 : reciprocal 50906 51677 = 1461711 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v51677_52449 : reciprocal 51677 52449 = 1306648 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v50906_52449 : reciprocal 50906 52449 = 2768359 :=
  recip_join (by decide) (by decide) v50906_51677 v51677_52449

private theorem v49363_52449 : reciprocal 49363 52449 = 5622968 :=
  recip_join (by decide) (by decide) v49363_50906 v50906_52449

private theorem v52449_53268 : reciprocal 52449 53268 = 1456646 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v53268_54088 : reciprocal 53268 54088 = 1378598 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v52449_54088 : reciprocal 52449 54088 = 2835244 :=
  recip_join (by decide) (by decide) v52449_53268 v53268_54088

private theorem v54088_54908 : reciprocal 54088 54908 = 1376210 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v54908_55728 : reciprocal 54908 55728 = 1337381 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v54088_55728 : reciprocal 54088 55728 = 2713591 :=
  recip_join (by decide) (by decide) v54088_54908 v54908_55728

private theorem v52449_55728 : reciprocal 52449 55728 = 5548835 :=
  recip_join (by decide) (by decide) v52449_54088 v54088_55728

private theorem v55728_56598 : reciprocal 55728 56598 = 1477722 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v56598_57469 : reciprocal 56598 57469 = 1508136 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v55728_57469 : reciprocal 55728 57469 = 2985858 :=
  recip_join (by decide) (by decide) v55728_56598 v56598_57469

private theorem v57469_58340 : reciprocal 57469 58340 = 1398657 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v58340_59211 : reciprocal 58340 59211 = 1377702 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v57469_59211 : reciprocal 57469 59211 = 2776359 :=
  recip_join (by decide) (by decide) v57469_58340 v58340_59211

private theorem v55728_59211 : reciprocal 55728 59211 = 5762217 :=
  recip_join (by decide) (by decide) v55728_57469 v57469_59211

private theorem v59211_60136 : reciprocal 59211 60136 = 1407868 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v60136_61061 : reciprocal 60136 61061 = 1336259 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v59211_61061 : reciprocal 59211 61061 = 2744127 :=
  recip_join (by decide) (by decide) v59211_60136 v60136_61061

private theorem v61061_61986 : reciprocal 61061 61986 = 1267369 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v61986_62912 : reciprocal 61986 62912 = 1281365 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v61061_62912 : reciprocal 61061 62912 = 2548734 :=
  recip_join (by decide) (by decide) v61061_61986 v61986_62912

private theorem v59211_62912 : reciprocal 59211 62912 = 5292861 :=
  recip_join (by decide) (by decide) v59211_61061 v61061_62912

private theorem v62912_63895 : reciprocal 62912 63895 = 1513584 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v63895_64878 : reciprocal 63895 64878 = 1195786 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v62912_64878 : reciprocal 62912 64878 = 2709370 :=
  recip_join (by decide) (by decide) v62912_63895 v63895_64878

private theorem v64878_65861 : reciprocal 64878 65861 = 1468270 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v65861_66844 : reciprocal 65861 66844 = 1220572 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v64878_66844 : reciprocal 64878 66844 = 2688842 :=
  recip_join (by decide) (by decide) v64878_65861 v65861_66844

private theorem v62912_66844 : reciprocal 62912 66844 = 5398212 :=
  recip_join (by decide) (by decide) v62912_64878 v64878_66844

private theorem v66844_67888 : reciprocal 66844 67888 = 1499331 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v67888_68933 : reciprocal 67888 68933 = 1315317 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v66844_68933 : reciprocal 66844 68933 = 2814648 :=
  recip_join (by decide) (by decide) v66844_67888 v67888_68933

private theorem v68933_69977 : reciprocal 68933 69977 = 1180667 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v69977_71022 : reciprocal 69977 71022 = 1432697 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v68933_71022 : reciprocal 68933 71022 = 2613364 :=
  recip_join (by decide) (by decide) v68933_69977 v69977_71022

private theorem v66844_71022 : reciprocal 66844 71022 = 5428012 :=
  recip_join (by decide) (by decide) v66844_68933 v68933_71022

private theorem v71022_72131 : reciprocal 71022 72131 = 1480724 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v72131_73241 : reciprocal 72131 73241 = 1307204 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v71022_73241 : reciprocal 71022 73241 = 2787928 :=
  recip_join (by decide) (by decide) v71022_72131 v72131_73241

private theorem v73241_74351 : reciprocal 73241 74351 = 1327957 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v74351_75461 : reciprocal 74351 75461 = 1348560 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v73241_75461 : reciprocal 73241 75461 = 2676517 :=
  recip_join (by decide) (by decide) v73241_74351 v74351_75461

private theorem v71022_75461 : reciprocal 71022 75461 = 5464445 :=
  recip_join (by decide) (by decide) v71022_73241 v73241_75461

private theorem v75461_76640 : reciprocal 75461 76640 = 1354623 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v76640_77819 : reciprocal 76640 77819 = 1449524 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v75461_77819 : reciprocal 75461 77819 = 2804147 :=
  recip_join (by decide) (by decide) v75461_76640 v76640_77819

private theorem v77819_78998 : reciprocal 77819 78998 = 1236829 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v78998_80178 : reciprocal 78998 80178 = 1318968 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v77819_80178 : reciprocal 77819 80178 = 2555797 :=
  recip_join (by decide) (by decide) v77819_78998 v78998_80178

private theorem v75461_80178 : reciprocal 75461 80178 = 5359944 :=
  recip_join (by decide) (by decide) v75461_77819 v77819_80178

private theorem v80178_81431 : reciprocal 80178 81431 = 1435454 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v81431_82684 : reciprocal 81431 82684 = 1389157 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v80178_82684 : reciprocal 80178 82684 = 2824611 :=
  recip_join (by decide) (by decide) v80178_81431 v81431_82684

private theorem v82684_83937 : reciprocal 82684 83937 = 1260337 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v83937_85190 : reciprocal 83937 85190 = 1265415 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v82684_85190 : reciprocal 82684 85190 = 2525752 :=
  recip_join (by decide) (by decide) v82684_83937 v83937_85190

private theorem v80178_85190 : reciprocal 80178 85190 = 5350363 :=
  recip_join (by decide) (by decide) v80178_82684 v82684_85190

private theorem v85190_86521 : reciprocal 85190 86521 = 1397512 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v86521_87852 : reciprocal 86521 87852 = 1329906 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v85190_87852 : reciprocal 85190 87852 = 2727418 :=
  recip_join (by decide) (by decide) v85190_86521 v86521_87852

private theorem v87852_89183 : reciprocal 87852 89183 = 1219634 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v89183_90515 : reciprocal 89183 90515 = 1391286 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v87852_90515 : reciprocal 87852 90515 = 2610920 :=
  recip_join (by decide) (by decide) v87852_89183 v89183_90515

private theorem v85190_90515 : reciprocal 85190 90515 = 5338338 :=
  recip_join (by decide) (by decide) v85190_87852 v87852_90515

private theorem v90515_91929 : reciprocal 90515 91929 = 1282710 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v91929_93344 : reciprocal 91929 93344 = 1489574 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v90515_93344 : reciprocal 90515 93344 = 2772284 :=
  recip_join (by decide) (by decide) v90515_91929 v91929_93344

private theorem v93344_94758 : reciprocal 93344 94758 = 1254343 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v94758_96173 : reciprocal 94758 96173 = 1351572 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v93344_96173 : reciprocal 93344 96173 = 2605915 :=
  recip_join (by decide) (by decide) v93344_94758 v94758_96173

private theorem v90515_96173 : reciprocal 90515 96173 = 5378199 :=
  recip_join (by decide) (by decide) v90515_93344 v93344_96173

private theorem v96173_97675 : reciprocal 96173 97675 = 1320647 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v97675_99178 : reciprocal 97675 99178 = 1320097 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v96173_99178 : reciprocal 96173 99178 = 2640744 :=
  recip_join (by decide) (by decide) v96173_97675 v97675_99178

private theorem v99178_100681 : reciprocal 99178 100681 = 1260791 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v100681_102184 : reciprocal 100681 102184 = 1350251 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v99178_102184 : reciprocal 99178 102184 = 2611042 :=
  recip_join (by decide) (by decide) v99178_100681 v100681_102184

private theorem v96173_102184 : reciprocal 96173 102184 = 5251786 :=
  recip_join (by decide) (by decide) v96173_99178 v99178_102184

private theorem v102184_102982 : reciprocal 102184 102982 = 653288 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v102982_103780 : reciprocal 102982 103780 = 580361 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v102184_103780 : reciprocal 102184 103780 = 1233649 :=
  recip_join (by decide) (by decide) v102184_102982 v102982_103780

private theorem v103780_104578 : reciprocal 103780 104578 = 681552 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v104578_105377 : reciprocal 104578 105377 = 676368 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v103780_105377 : reciprocal 103780 105377 = 1357920 :=
  recip_join (by decide) (by decide) v103780_104578 v104578_105377

private theorem v102184_105377 : reciprocal 102184 105377 = 2591569 :=
  recip_join (by decide) (by decide) v102184_103780 v103780_105377

private theorem v105377_106175 : reciprocal 105377 106175 = 595707 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v106175_106974 : reciprocal 106175 106974 = 741287 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v105377_106974 : reciprocal 105377 106974 = 1336994 :=
  recip_join (by decide) (by decide) v105377_106175 v106175_106974

private theorem v106974_107772 : reciprocal 106974 107772 = 540179 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v107772_108571 : reciprocal 107772 108571 = 665594 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v106974_108571 : reciprocal 106974 108571 = 1205773 :=
  recip_join (by decide) (by decide) v106974_107772 v107772_108571

private theorem v105377_108571 : reciprocal 105377 108571 = 2542767 :=
  recip_join (by decide) (by decide) v105377_106974 v106974_108571

private theorem v102184_108571 : reciprocal 102184 108571 = 5134336 :=
  recip_join (by decide) (by decide) v102184_105377 v105377_108571

private theorem v108571_109419 : reciprocal 108571 109419 = 687999 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v109419_110267 : reciprocal 109419 110267 = 628360 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v108571_110267 : reciprocal 108571 110267 = 1316359 :=
  recip_join (by decide) (by decide) v108571_109419 v109419_110267

private theorem v110267_111115 : reciprocal 110267 111115 = 668475 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v111115_111964 : reciprocal 111115 111964 = 654362 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v110267_111964 : reciprocal 110267 111964 = 1322837 :=
  recip_join (by decide) (by decide) v110267_111115 v111115_111964

private theorem v108571_111964 : reciprocal 108571 111964 = 2639196 :=
  recip_join (by decide) (by decide) v108571_110267 v110267_111964

private theorem v111964_112812 : reciprocal 111964 112812 = 614017 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v112812_113660 : reciprocal 112812 113660 = 662478 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v111964_113660 : reciprocal 111964 113660 = 1276495 :=
  recip_join (by decide) (by decide) v111964_112812 v112812_113660

private theorem v113660_114508 : reciprocal 113660 114508 = 604819 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v114508_115357 : reciprocal 114508 115357 = 643776 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v113660_115357 : reciprocal 113660 115357 = 1248595 :=
  recip_join (by decide) (by decide) v113660_114508 v114508_115357

private theorem v111964_115357 : reciprocal 111964 115357 = 2525090 :=
  recip_join (by decide) (by decide) v111964_113660 v113660_115357

private theorem v108571_115357 : reciprocal 108571 115357 = 5164286 :=
  recip_join (by decide) (by decide) v108571_111964 v111964_115357

private theorem v115357_116258 : reciprocal 115357 116258 = 690699 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v116258_117159 : reciprocal 116258 117159 = 625420 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v115357_117159 : reciprocal 115357 117159 = 1316119 :=
  recip_join (by decide) (by decide) v115357_116258 v116258_117159

private theorem v117159_118060 : reciprocal 117159 118060 = 705618 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v118060_118962 : reciprocal 118060 118962 = 607410 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v117159_118962 : reciprocal 117159 118962 = 1313028 :=
  recip_join (by decide) (by decide) v117159_118060 v118060_118962

private theorem v115357_118962 : reciprocal 115357 118962 = 2629147 :=
  recip_join (by decide) (by decide) v115357_117159 v117159_118962

private theorem v118962_119863 : reciprocal 118962 119863 = 644656 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v119863_120764 : reciprocal 119863 120764 = 631600 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v118962_120764 : reciprocal 118962 120764 = 1276256 :=
  recip_join (by decide) (by decide) v118962_119863 v119863_120764

private theorem v120764_121665 : reciprocal 120764 121665 = 717671 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v121665_122567 : reciprocal 121665 122567 = 630330 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v120764_122567 : reciprocal 120764 122567 = 1348001 :=
  recip_join (by decide) (by decide) v120764_121665 v121665_122567

private theorem v118962_122567 : reciprocal 118962 122567 = 2624257 :=
  recip_join (by decide) (by decide) v118962_120764 v120764_122567

private theorem v115357_122567 : reciprocal 115357 122567 = 5253404 :=
  recip_join (by decide) (by decide) v115357_118962 v118962_122567

private theorem v122567_123524 : reciprocal 122567 123524 = 641894 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v123524_124482 : reciprocal 123524 124482 = 669309 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v122567_124482 : reciprocal 122567 124482 = 1311203 :=
  recip_join (by decide) (by decide) v122567_123524 v123524_124482

private theorem v124482_125439 : reciprocal 124482 125439 = 648133 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v125439_126397 : reciprocal 125439 126397 = 643267 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v124482_126397 : reciprocal 124482 126397 = 1291400 :=
  recip_join (by decide) (by decide) v124482_125439 v125439_126397

private theorem v122567_126397 : reciprocal 122567 126397 = 2602603 :=
  recip_join (by decide) (by decide) v122567_124482 v124482_126397

private theorem v126397_127354 : reciprocal 126397 127354 = 606872 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v127354_128312 : reciprocal 127354 128312 = 633620 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v126397_128312 : reciprocal 126397 128312 = 1240492 :=
  recip_join (by decide) (by decide) v126397_127354 v127354_128312

private theorem v128312_129270 : reciprocal 128312 129270 = 675569 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v129270_130228 : reciprocal 129270 130228 = 624335 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v128312_130228 : reciprocal 128312 130228 = 1299904 :=
  recip_join (by decide) (by decide) v128312_129270 v129270_130228

private theorem v126397_130228 : reciprocal 126397 130228 = 2540396 :=
  recip_join (by decide) (by decide) v126397_128312 v128312_130228

private theorem v122567_130228 : reciprocal 122567 130228 = 5142999 :=
  recip_join (by decide) (by decide) v122567_126397 v126397_130228

private theorem v130228_131245 : reciprocal 130228 131245 = 635010 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v131245_132263 : reciprocal 131245 132263 = 645164 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v130228_132263 : reciprocal 130228 132263 = 1280174 :=
  recip_join (by decide) (by decide) v130228_131245 v131245_132263

private theorem v132263_133280 : reciprocal 132263 133280 = 692865 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v133280_134298 : reciprocal 133280 134298 = 627742 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v132263_134298 : reciprocal 132263 134298 = 1320607 :=
  recip_join (by decide) (by decide) v132263_133280 v133280_134298

private theorem v130228_134298 : reciprocal 130228 134298 = 2600781 :=
  recip_join (by decide) (by decide) v130228_132263 v132263_134298

private theorem v134298_135315 : reciprocal 134298 135315 = 593358 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v135315_136333 : reciprocal 135315 136333 = 662713 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v134298_136333 : reciprocal 134298 136333 = 1256071 :=
  recip_join (by decide) (by decide) v134298_135315 v135315_136333

private theorem v136333_137350 : reciprocal 136333 137350 = 679797 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v137350_138368 : reciprocal 137350 138368 = 616596 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v136333_138368 : reciprocal 136333 138368 = 1296393 :=
  recip_join (by decide) (by decide) v136333_137350 v137350_138368

private theorem v134298_138368 : reciprocal 134298 138368 = 2552464 :=
  recip_join (by decide) (by decide) v134298_136333 v136333_138368

private theorem v130228_138368 : reciprocal 130228 138368 = 5153245 :=
  recip_join (by decide) (by decide) v130228_134298 v134298_138368

private theorem v138368_139449 : reciprocal 138368 139449 = 655125 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v139449_140530 : reciprocal 139449 140530 = 649982 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v138368_140530 : reciprocal 138368 140530 = 1305107 :=
  recip_join (by decide) (by decide) v138368_139449 v139449_140530

private theorem v140530_141611 : reciprocal 140530 141611 = 652270 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v141611_142692 : reciprocal 141611 142692 = 661446 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v140530_142692 : reciprocal 140530 142692 = 1313716 :=
  recip_join (by decide) (by decide) v140530_141611 v141611_142692

private theorem v138368_142692 : reciprocal 138368 142692 = 2618823 :=
  recip_join (by decide) (by decide) v138368_140530 v140530_142692

private theorem v142692_143773 : reciprocal 142692 143773 = 593368 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v143773_144854 : reciprocal 143773 144854 = 602778 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v142692_144854 : reciprocal 142692 144854 = 1196146 :=
  recip_join (by decide) (by decide) v142692_143773 v143773_144854

private theorem v144854_145935 : reciprocal 144854 145935 = 618901 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v145935_147016 : reciprocal 145935 147016 = 621275 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v144854_147016 : reciprocal 144854 147016 = 1240176 :=
  recip_join (by decide) (by decide) v144854_145935 v145935_147016

private theorem v142692_147016 : reciprocal 142692 147016 = 2436322 :=
  recip_join (by decide) (by decide) v142692_144854 v144854_147016

private theorem v138368_147016 : reciprocal 138368 147016 = 5055145 :=
  recip_join (by decide) (by decide) v138368_142692 v142692_147016

private theorem v147016_148164 : reciprocal 147016 148164 = 643705 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v148164_149313 : reciprocal 148164 149313 = 678863 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v147016_149313 : reciprocal 147016 149313 = 1322568 :=
  recip_join (by decide) (by decide) v147016_148164 v148164_149313

private theorem v149313_150461 : reciprocal 149313 150461 = 673822 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v150461_151610 : reciprocal 150461 151610 = 668492 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v149313_151610 : reciprocal 149313 151610 = 1342314 :=
  recip_join (by decide) (by decide) v149313_150461 v150461_151610

private theorem v147016_151610 : reciprocal 147016 151610 = 2664882 :=
  recip_join (by decide) (by decide) v147016_149313 v149313_151610

private theorem v151610_152758 : reciprocal 151610 152758 = 630833 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v152758_153907 : reciprocal 152758 153907 = 606627 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v151610_153907 : reciprocal 151610 153907 = 1237460 :=
  recip_join (by decide) (by decide) v151610_152758 v152758_153907

private theorem v153907_155056 : reciprocal 153907 155056 = 634399 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v155056_156205 : reciprocal 155056 156205 = 610480 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v153907_156205 : reciprocal 153907 156205 = 1244879 :=
  recip_join (by decide) (by decide) v153907_155056 v155056_156205

private theorem v151610_156205 : reciprocal 151610 156205 = 2482339 :=
  recip_join (by decide) (by decide) v151610_153907 v153907_156205

private theorem v147016_156205 : reciprocal 147016 156205 = 5147221 :=
  recip_join (by decide) (by decide) v147016_151610 v151610_156205

private theorem v156205_157425 : reciprocal 156205 157425 = 656654 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v157425_158645 : reciprocal 157425 158645 = 620039 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v156205_158645 : reciprocal 156205 158645 = 1276693 :=
  recip_join (by decide) (by decide) v156205_157425 v157425_158645

private theorem v158645_159865 : reciprocal 158645 159865 = 640228 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v159865_161086 : reciprocal 159865 161086 = 629242 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v158645_161086 : reciprocal 158645 161086 = 1269470 :=
  recip_join (by decide) (by decide) v158645_159865 v159865_161086

private theorem v156205_161086 : reciprocal 156205 161086 = 2546163 :=
  recip_join (by decide) (by decide) v156205_158645 v158645_161086

private theorem v161086_162306 : reciprocal 161086 162306 = 599853 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v162306_163527 : reciprocal 162306 163527 = 626017 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v161086_163527 : reciprocal 161086 163527 = 1225870 :=
  recip_join (by decide) (by decide) v161086_162306 v162306_163527

private theorem v163527_164747 : reciprocal 163527 164747 = 627485 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v164747_165968 : reciprocal 164747 165968 = 568310 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v163527_165968 : reciprocal 163527 165968 = 1195795 :=
  recip_join (by decide) (by decide) v163527_164747 v164747_165968

private theorem v161086_165968 : reciprocal 161086 165968 = 2421665 :=
  recip_join (by decide) (by decide) v161086_163527 v163527_165968

private theorem v156205_165968 : reciprocal 156205 165968 = 4967828 :=
  recip_join (by decide) (by decide) v156205_161086 v161086_165968

private theorem v165968_167264 : reciprocal 165968 167264 = 653964 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v167264_168561 : reciprocal 167264 168561 = 589565 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v165968_168561 : reciprocal 165968 168561 = 1243529 :=
  recip_join (by decide) (by decide) v165968_167264 v167264_168561

private theorem v168561_169857 : reciprocal 168561 169857 = 614456 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v169857_171154 : reciprocal 169857 171154 = 656895 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v168561_171154 : reciprocal 168561 171154 = 1271351 :=
  recip_join (by decide) (by decide) v168561_169857 v169857_171154

private theorem v165968_171154 : reciprocal 165968 171154 = 2514880 :=
  recip_join (by decide) (by decide) v165968_168561 v168561_171154

private theorem v171154_172450 : reciprocal 171154 172450 = 651759 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v172450_173747 : reciprocal 172450 173747 = 600755 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v171154_173747 : reciprocal 171154 173747 = 1252514 :=
  recip_join (by decide) (by decide) v171154_172450 v172450_173747

private theorem v173747_175044 : reciprocal 173747 175044 = 613544 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v175044_176341 : reciprocal 175044 176341 = 597359 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v173747_176341 : reciprocal 173747 176341 = 1210903 :=
  recip_join (by decide) (by decide) v173747_175044 v175044_176341

private theorem v171154_176341 : reciprocal 171154 176341 = 2463417 :=
  recip_join (by decide) (by decide) v171154_173747 v173747_176341

private theorem v165968_176341 : reciprocal 165968 176341 = 4978297 :=
  recip_join (by decide) (by decide) v165968_171154 v171154_176341

private theorem v176341_177718 : reciprocal 176341 177718 = 627229 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v177718_179096 : reciprocal 177718 179096 = 678111 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v176341_179096 : reciprocal 176341 179096 = 1305340 :=
  recip_join (by decide) (by decide) v176341_177718 v177718_179096

private theorem v179096_180474 : reciprocal 179096 180474 = 695245 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v180474_181852 : reciprocal 180474 181852 = 535323 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v179096_181852 : reciprocal 179096 181852 = 1230568 :=
  recip_join (by decide) (by decide) v179096_180474 v180474_181852

private theorem v176341_181852 : reciprocal 176341 181852 = 2535908 :=
  recip_join (by decide) (by decide) v176341_179096 v179096_181852

private theorem v181852_183229 : reciprocal 181852 183229 = 646547 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v183229_184607 : reciprocal 183229 184607 = 625345 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v181852_184607 : reciprocal 181852 184607 = 1271892 :=
  recip_join (by decide) (by decide) v181852_183229 v183229_184607

private theorem v184607_185985 : reciprocal 184607 185985 = 663688 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v185985_187363 : reciprocal 185985 187363 = 621372 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v184607_187363 : reciprocal 184607 187363 = 1285060 :=
  recip_join (by decide) (by decide) v184607_185985 v185985_187363

private theorem v181852_187363 : reciprocal 181852 187363 = 2556952 :=
  recip_join (by decide) (by decide) v181852_184607 v184607_187363

private theorem v176341_187363 : reciprocal 176341 187363 = 5092860 :=
  recip_join (by decide) (by decide) v176341_181852 v181852_187363

private theorem v187363_188826 : reciprocal 187363 188826 = 606066 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v188826_190290 : reciprocal 188826 190290 = 648946 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v187363_190290 : reciprocal 187363 190290 = 1255012 :=
  recip_join (by decide) (by decide) v187363_188826 v188826_190290

private theorem v190290_191754 : reciprocal 190290 191754 = 633348 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v191754_193218 : reciprocal 191754 193218 = 649291 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v190290_193218 : reciprocal 190290 193218 = 1282639 :=
  recip_join (by decide) (by decide) v190290_191754 v191754_193218

private theorem v187363_193218 : reciprocal 187363 193218 = 2537651 :=
  recip_join (by decide) (by decide) v187363_190290 v190290_193218

private theorem v193218_194682 : reciprocal 193218 194682 = 577512 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v194682_196146 : reciprocal 194682 196146 = 634530 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v193218_196146 : reciprocal 193218 196146 = 1212042 :=
  recip_join (by decide) (by decide) v193218_194682 v194682_196146

private theorem v196146_197610 : reciprocal 196146 197610 = 604311 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v197610_199074 : reciprocal 197610 199074 = 625101 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v196146_199074 : reciprocal 196146 199074 = 1229412 :=
  recip_join (by decide) (by decide) v196146_197610 v197610_199074

private theorem v193218_199074 : reciprocal 193218 199074 = 2441454 :=
  recip_join (by decide) (by decide) v193218_196146 v196146_199074

private theorem v187363_199074 : reciprocal 187363 199074 = 4979105 :=
  recip_join (by decide) (by decide) v187363_193218 v193218_199074

private theorem v199074_199851 : reciprocal 199074 199851 = 305735 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v199851_200629 : reciprocal 199851 200629 = 299628 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v199074_200629 : reciprocal 199074 200629 = 605363 :=
  recip_join (by decide) (by decide) v199074_199851 v199851_200629

private theorem v200629_201406 : reciprocal 200629 201406 = 288501 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v201406_202184 : reciprocal 201406 202184 = 351812 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v200629_202184 : reciprocal 200629 202184 = 640313 :=
  recip_join (by decide) (by decide) v200629_201406 v201406_202184

private theorem v199074_202184 : reciprocal 199074 202184 = 1245676 :=
  recip_join (by decide) (by decide) v199074_200629 v200629_202184

private theorem v202184_202961 : reciprocal 202184 202961 = 291209 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v202961_203739 : reciprocal 202961 203739 = 295048 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v202184_203739 : reciprocal 202184 203739 = 586257 :=
  recip_join (by decide) (by decide) v202184_202961 v202961_203739

private theorem v203739_204517 : reciprocal 203739 204517 = 313497 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v204517_205295 : reciprocal 204517 205295 = 292782 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v203739_205295 : reciprocal 203739 205295 = 606279 :=
  recip_join (by decide) (by decide) v203739_204517 v204517_205295

private theorem v202184_205295 : reciprocal 202184 205295 = 1192536 :=
  recip_join (by decide) (by decide) v202184_203739 v203739_205295

private theorem v199074_205295 : reciprocal 199074 205295 = 2438212 :=
  recip_join (by decide) (by decide) v199074_202184 v202184_205295

private theorem v205295_206072 : reciprocal 205295 206072 = 325722 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v206072_206850 : reciprocal 206072 206850 = 305154 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v205295_206850 : reciprocal 205295 206850 = 630876 :=
  recip_join (by decide) (by decide) v205295_206072 v206072_206850

private theorem v206850_207628 : reciprocal 206850 207628 = 332883 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v207628_208406 : reciprocal 207628 208406 = 317239 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v206850_208406 : reciprocal 206850 208406 = 650122 :=
  recip_join (by decide) (by decide) v206850_207628 v207628_208406

private theorem v205295_208406 : reciprocal 205295 208406 = 1280998 :=
  recip_join (by decide) (by decide) v205295_206850 v206850_208406

private theorem v208406_209183 : reciprocal 208406 209183 = 287380 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v209183_209961 : reciprocal 209183 209961 = 348319 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v208406_209961 : reciprocal 208406 209961 = 635699 :=
  recip_join (by decide) (by decide) v208406_209183 v209183_209961

private theorem v209961_210739 : reciprocal 209961 210739 = 318527 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v210739_211517 : reciprocal 210739 211517 = 312569 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v209961_211517 : reciprocal 209961 211517 = 631096 :=
  recip_join (by decide) (by decide) v209961_210739 v210739_211517

private theorem v208406_211517 : reciprocal 208406 211517 = 1266795 :=
  recip_join (by decide) (by decide) v208406_209961 v209961_211517

private theorem v205295_211517 : reciprocal 205295 211517 = 2547793 :=
  recip_join (by decide) (by decide) v205295_208406 v208406_211517

private theorem v199074_211517 : reciprocal 199074 211517 = 4986005 :=
  recip_join (by decide) (by decide) v199074_205295 v205295_211517

private theorem v211517_212343 : reciprocal 211517 212343 = 292554 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v212343_213169 : reciprocal 212343 213169 = 286668 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v211517_213169 : reciprocal 211517 213169 = 579222 :=
  recip_join (by decide) (by decide) v211517_212343 v212343_213169

private theorem v213169_213995 : reciprocal 213169 213995 = 318369 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v213995_214822 : reciprocal 213995 214822 = 345079 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v213169_214822 : reciprocal 213169 214822 = 663448 :=
  recip_join (by decide) (by decide) v213169_213995 v213995_214822

private theorem v211517_214822 : reciprocal 211517 214822 = 1242670 :=
  recip_join (by decide) (by decide) v211517_213169 v213169_214822

private theorem v214822_215648 : reciprocal 214822 215648 = 264788 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v215648_216474 : reciprocal 215648 216474 = 286950 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v214822_216474 : reciprocal 214822 216474 = 551738 :=
  recip_join (by decide) (by decide) v214822_215648 v215648_216474

private theorem v216474_217300 : reciprocal 216474 217300 = 299675 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v217300_218127 : reciprocal 217300 218127 = 316947 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v216474_218127 : reciprocal 216474 218127 = 616622 :=
  recip_join (by decide) (by decide) v216474_217300 v217300_218127

private theorem v214822_218127 : reciprocal 214822 218127 = 1168360 :=
  recip_join (by decide) (by decide) v214822_216474 v216474_218127

private theorem v211517_218127 : reciprocal 211517 218127 = 2411030 :=
  recip_join (by decide) (by decide) v211517_214822 v214822_218127

private theorem v218127_218953 : reciprocal 218127 218953 = 306531 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v218953_219779 : reciprocal 218953 219779 = 332731 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v218127_219779 : reciprocal 218127 219779 = 639262 :=
  recip_join (by decide) (by decide) v218127_218953 v218953_219779

private theorem v219779_220605 : reciprocal 219779 220605 = 313356 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v220605_221432 : reciprocal 220605 221432 = 298592 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v219779_221432 : reciprocal 219779 221432 = 611948 :=
  recip_join (by decide) (by decide) v219779_220605 v220605_221432

private theorem v218127_221432 : reciprocal 218127 221432 = 1251210 :=
  recip_join (by decide) (by decide) v218127_219779 v219779_221432

private theorem v221432_222258 : reciprocal 221432 222258 = 311010 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v222258_223084 : reciprocal 222258 223084 = 300845 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v221432_223084 : reciprocal 221432 223084 = 611855 :=
  recip_join (by decide) (by decide) v221432_222258 v222258_223084

private theorem v223084_223910 : reciprocal 223084 223910 = 295311 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v223910_224737 : reciprocal 223910 224737 = 303099 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v223084_224737 : reciprocal 223084 224737 = 598410 :=
  recip_join (by decide) (by decide) v223084_223910 v223910_224737

private theorem v221432_224737 : reciprocal 221432 224737 = 1210265 :=
  recip_join (by decide) (by decide) v221432_223084 v223084_224737

private theorem v218127_224737 : reciprocal 218127 224737 = 2461475 :=
  recip_join (by decide) (by decide) v218127_221432 v221432_224737

private theorem v211517_224737 : reciprocal 211517 224737 = 4872505 :=
  recip_join (by decide) (by decide) v211517_218127 v218127_224737

private theorem v224737_225614 : reciprocal 224737 225614 = 328575 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v225614_226492 : reciprocal 225614 226492 = 305204 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v224737_226492 : reciprocal 224737 226492 = 633779 :=
  recip_join (by decide) (by decide) v224737_225614 v225614_226492

private theorem v226492_227370 : reciprocal 226492 227370 = 286416 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v227370_228248 : reciprocal 227370 228248 = 311702 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v226492_228248 : reciprocal 226492 228248 = 598118 :=
  recip_join (by decide) (by decide) v226492_227370 v227370_228248

private theorem v224737_228248 : reciprocal 224737 228248 = 1231897 :=
  recip_join (by decide) (by decide) v224737_226492 v226492_228248

private theorem v228248_229126 : reciprocal 228248 229126 = 336709 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v229126_230004 : reciprocal 229126 230004 = 361522 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v228248_230004 : reciprocal 228248 230004 = 698231 :=
  recip_join (by decide) (by decide) v228248_229126 v229126_230004

private theorem v230004_230882 : reciprocal 230004 230882 = 321093 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v230882_231760 : reciprocal 230882 231760 = 293923 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v230004_231760 : reciprocal 230004 231760 = 615016 :=
  recip_join (by decide) (by decide) v230004_230882 v230882_231760

private theorem v228248_231760 : reciprocal 228248 231760 = 1313247 :=
  recip_join (by decide) (by decide) v228248_230004 v230004_231760

private theorem v224737_231760 : reciprocal 224737 231760 = 2545144 :=
  recip_join (by decide) (by decide) v224737_228248 v228248_231760

private theorem v231760_232638 : reciprocal 231760 232638 = 288518 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v232638_233516 : reciprocal 232638 233516 = 278850 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v231760_233516 : reciprocal 231760 233516 = 567368 :=
  recip_join (by decide) (by decide) v231760_232638 v232638_233516

private theorem v233516_234394 : reciprocal 233516 234394 = 294851 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v234394_235272 : reciprocal 234394 235272 = 310826 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v233516_235272 : reciprocal 233516 235272 = 605677 :=
  recip_join (by decide) (by decide) v233516_234394 v234394_235272

private theorem v231760_235272 : reciprocal 231760 235272 = 1173045 :=
  recip_join (by decide) (by decide) v231760_233516 v233516_235272

private theorem v235272_236150 : reciprocal 235272 236150 = 267237 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v236150_237028 : reciprocal 236150 237028 = 283144 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v235272_237028 : reciprocal 235272 237028 = 550381 :=
  recip_join (by decide) (by decide) v235272_236150 v236150_237028

private theorem v237028_237906 : reciprocal 237028 237906 = 265287 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v237906_238784 : reciprocal 237906 238784 = 323048 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v237028_238784 : reciprocal 237028 238784 = 588335 :=
  recip_join (by decide) (by decide) v237028_237906 v237906_238784

private theorem v235272_238784 : reciprocal 235272 238784 = 1138716 :=
  recip_join (by decide) (by decide) v235272_237028 v237028_238784

private theorem v231760_238784 : reciprocal 231760 238784 = 2311761 :=
  recip_join (by decide) (by decide) v231760_235272 v235272_238784

private theorem v224737_238784 : reciprocal 224737 238784 = 4856905 :=
  recip_join (by decide) (by decide) v224737_231760 v231760_238784

private theorem v238784_239716 : reciprocal 238784 239716 = 313429 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v239716_240649 : reciprocal 239716 240649 = 308075 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v238784_240649 : reciprocal 238784 240649 = 621504 :=
  recip_join (by decide) (by decide) v238784_239716 v239716_240649

private theorem v240649_241582 : reciprocal 240649 241582 = 323444 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v241582_242515 : reciprocal 241582 242515 = 330493 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v240649_242515 : reciprocal 240649 242515 = 653937 :=
  recip_join (by decide) (by decide) v240649_241582 v241582_242515

private theorem v238784_242515 : reciprocal 238784 242515 = 1275441 :=
  recip_join (by decide) (by decide) v238784_240649 v240649_242515

private theorem v242515_243447 : reciprocal 242515 243447 = 288062 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v243447_244380 : reciprocal 243447 244380 = 315646 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v242515_244380 : reciprocal 242515 244380 = 603708 :=
  recip_join (by decide) (by decide) v242515_243447 v243447_244380

private theorem v244380_245313 : reciprocal 244380 245313 = 318573 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v245313_246246 : reciprocal 245313 246246 = 309181 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v244380_246246 : reciprocal 244380 246246 = 627754 :=
  recip_join (by decide) (by decide) v244380_245313 v245313_246246

private theorem v242515_246246 : reciprocal 242515 246246 = 1231462 :=
  recip_join (by decide) (by decide) v242515_244380 v244380_246246

private theorem v238784_246246 : reciprocal 238784 246246 = 2506903 :=
  recip_join (by decide) (by decide) v238784_242515 v242515_246246

private theorem v246246_247178 : reciprocal 246246 247178 = 299932 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v247178_248111 : reciprocal 247178 248111 = 322991 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v246246_248111 : reciprocal 246246 248111 = 622923 :=
  recip_join (by decide) (by decide) v246246_247178 v247178_248111

private theorem v248111_249044 : reciprocal 248111 249044 = 321812 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v249044_249977 : reciprocal 249044 249977 = 308562 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v248111_249977 : reciprocal 248111 249977 = 630374 :=
  recip_join (by decide) (by decide) v248111_249044 v249044_249977

private theorem v246246_249977 : reciprocal 246246 249977 = 1253297 :=
  recip_join (by decide) (by decide) v246246_248111 v248111_249977

private theorem v249977_250909 : reciprocal 249977 250909 = 255501 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v250909_251842 : reciprocal 250909 251842 = 322219 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v249977_251842 : reciprocal 249977 251842 = 577720 :=
  recip_join (by decide) (by decide) v249977_250909 v250909_251842

private theorem v251842_252775 : reciprocal 251842 252775 = 293281 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v252775_253708 : reciprocal 252775 253708 = 284248 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v251842_253708 : reciprocal 251842 253708 = 577529 :=
  recip_join (by decide) (by decide) v251842_252775 v252775_253708

private theorem v249977_253708 : reciprocal 249977 253708 = 1155249 :=
  recip_join (by decide) (by decide) v249977_251842 v251842_253708

private theorem v246246_253708 : reciprocal 246246 253708 = 2408546 :=
  recip_join (by decide) (by decide) v246246_249977 v249977_253708

private theorem v238784_253708 : reciprocal 238784 253708 = 4915449 :=
  recip_join (by decide) (by decide) v238784_246246 v246246_253708

private theorem v253708_254699 : reciprocal 253708 254699 = 287210 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v254699_255690 : reciprocal 254699 255690 = 360494 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v253708_255690 : reciprocal 253708 255690 = 647704 :=
  recip_join (by decide) (by decide) v253708_254699 v254699_255690

private theorem v255690_256681 : reciprocal 255690 256681 = 304437 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v256681_257672 : reciprocal 256681 257672 = 279903 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v255690_257672 : reciprocal 255690 257672 = 584340 :=
  recip_join (by decide) (by decide) v255690_256681 v256681_257672

private theorem v253708_257672 : reciprocal 253708 257672 = 1232044 :=
  recip_join (by decide) (by decide) v253708_255690 v255690_257672

private theorem v257672_258663 : reciprocal 257672 258663 = 325303 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v258663_259654 : reciprocal 258663 259654 = 297077 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v257672_259654 : reciprocal 257672 259654 = 622380 :=
  recip_join (by decide) (by decide) v257672_258663 v258663_259654

private theorem v259654_260645 : reciprocal 259654 260645 = 288269 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v260645_261636 : reciprocal 260645 261636 = 294824 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v259654_261636 : reciprocal 259654 261636 = 583093 :=
  recip_join (by decide) (by decide) v259654_260645 v260645_261636

private theorem v257672_261636 : reciprocal 257672 261636 = 1205473 :=
  recip_join (by decide) (by decide) v257672_259654 v259654_261636

private theorem v253708_261636 : reciprocal 253708 261636 = 2437517 :=
  recip_join (by decide) (by decide) v253708_257672 v257672_261636

private theorem v261636_262627 : reciprocal 261636 262627 = 289886 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v262627_263618 : reciprocal 262627 263618 = 311584 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v261636_263618 : reciprocal 261636 263618 = 601470 :=
  recip_join (by decide) (by decide) v261636_262627 v262627_263618

private theorem v263618_264609 : reciprocal 263618 264609 = 287725 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v264609_265600 : reciprocal 264609 265600 = 313043 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v263618_265600 : reciprocal 263618 265600 = 600768 :=
  recip_join (by decide) (by decide) v263618_264609 v264609_265600

private theorem v261636_265600 : reciprocal 261636 265600 = 1202238 :=
  recip_join (by decide) (by decide) v261636_263618 v263618_265600

private theorem v265600_266591 : reciprocal 265600 266591 = 289354 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v266591_267582 : reciprocal 266591 267582 = 336899 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v265600_267582 : reciprocal 265600 267582 = 626253 :=
  recip_join (by decide) (by decide) v265600_266591 v266591_267582

private theorem v267582_268573 : reciprocal 267582 268573 = 294732 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v268573_269565 : reciprocal 268573 269565 = 323288 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v267582_269565 : reciprocal 267582 269565 = 618020 :=
  recip_join (by decide) (by decide) v267582_268573 v268573_269565

private theorem v265600_269565 : reciprocal 265600 269565 = 1244273 :=
  recip_join (by decide) (by decide) v265600_267582 v267582_269565

private theorem v261636_269565 : reciprocal 261636 269565 = 2446511 :=
  recip_join (by decide) (by decide) v261636_265600 v265600_269565

private theorem v253708_269565 : reciprocal 253708 269565 = 4884028 :=
  recip_join (by decide) (by decide) v253708_261636 v261636_269565

private theorem v269565_270618 : reciprocal 269565 270618 = 310926 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v270618_271671 : reciprocal 270618 271671 = 306078 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v269565_271671 : reciprocal 269565 271671 = 617004 :=
  recip_join (by decide) (by decide) v269565_270618 v270618_271671

private theorem v271671_272724 : reciprocal 271671 272724 = 315899 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v272724_273777 : reciprocal 272724 273777 = 274472 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v271671_273777 : reciprocal 271671 273777 = 590371 :=
  recip_join (by decide) (by decide) v271671_272724 v272724_273777

private theorem v269565_273777 : reciprocal 269565 273777 = 1207375 :=
  recip_join (by decide) (by decide) v269565_271671 v271671_273777

private theorem v273777_274830 : reciprocal 273777 274830 = 295265 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v274830_275883 : reciprocal 274830 275883 = 315948 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v273777_275883 : reciprocal 273777 275883 = 611213 :=
  recip_join (by decide) (by decide) v273777_274830 v274830_275883

private theorem v275883_276936 : reciprocal 275883 276936 = 332817 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v276936_277989 : reciprocal 276936 277989 = 273878 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v275883_277989 : reciprocal 275883 277989 = 606695 :=
  recip_join (by decide) (by decide) v275883_276936 v276936_277989

private theorem v273777_277989 : reciprocal 273777 277989 = 1217908 :=
  recip_join (by decide) (by decide) v273777_275883 v275883_277989

private theorem v269565_277989 : reciprocal 269565 277989 = 2425283 :=
  recip_join (by decide) (by decide) v269565_273777 v273777_277989

private theorem v277989_279042 : reciprocal 277989 279042 = 312326 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v279042_280095 : reciprocal 279042 280095 = 271807 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v277989_280095 : reciprocal 277989 280095 = 584133 :=
  recip_join (by decide) (by decide) v277989_279042 v279042_280095

private theorem v280095_281148 : reciprocal 280095 281148 = 313555 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v281148_282201 : reciprocal 281148 282201 = 326582 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v280095_282201 : reciprocal 280095 282201 = 640137 :=
  recip_join (by decide) (by decide) v280095_281148 v281148_282201

private theorem v277989_282201 : reciprocal 277989 282201 = 1224270 :=
  recip_join (by decide) (by decide) v277989_280095 v280095_282201

private theorem v282201_283254 : reciprocal 282201 283254 = 293524 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v283254_284307 : reciprocal 283254 284307 = 278297 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v282201_284307 : reciprocal 282201 284307 = 571821 :=
  recip_join (by decide) (by decide) v282201_283254 v283254_284307

private theorem v284307_285360 : reciprocal 284307 285360 = 312446 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v285360_286413 : reciprocal 285360 286413 = 258843 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v284307_286413 : reciprocal 284307 286413 = 571289 :=
  recip_join (by decide) (by decide) v284307_285360 v285360_286413

private theorem v282201_286413 : reciprocal 282201 286413 = 1143110 :=
  recip_join (by decide) (by decide) v282201_284307 v284307_286413

private theorem v277989_286413 : reciprocal 277989 286413 = 2367380 :=
  recip_join (by decide) (by decide) v277989_282201 v282201_286413

private theorem v269565_286413 : reciprocal 269565 286413 = 4792663 :=
  recip_join (by decide) (by decide) v269565_277989 v277989_286413

private theorem v286413_287531 : reciprocal 286413 287531 = 306649 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v287531_288650 : reciprocal 287531 288650 = 270690 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v286413_288650 : reciprocal 286413 288650 = 577339 :=
  recip_join (by decide) (by decide) v286413_287531 v287531_288650

private theorem v288650_289769 : reciprocal 288650 289769 = 331911 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v289769_290888 : reciprocal 289769 290888 = 323715 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v288650_290888 : reciprocal 288650 290888 = 655626 :=
  recip_join (by decide) (by decide) v288650_289769 v289769_290888

private theorem v286413_290888 : reciprocal 286413 290888 = 1232965 :=
  recip_join (by decide) (by decide) v286413_288650 v288650_290888

private theorem v290888_292006 : reciprocal 290888 292006 = 291614 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v292006_293125 : reciprocal 292006 293125 = 293915 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v290888_293125 : reciprocal 290888 293125 = 585529 :=
  recip_join (by decide) (by decide) v290888_292006 v292006_293125

private theorem v293125_294244 : reciprocal 293125 294244 = 279151 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v294244_295363 : reciprocal 294244 295363 = 305255 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v293125_295363 : reciprocal 293125 295363 = 584406 :=
  recip_join (by decide) (by decide) v293125_294244 v294244_295363

private theorem v290888_295363 : reciprocal 290888 295363 = 1169935 :=
  recip_join (by decide) (by decide) v290888_293125 v293125_295363

private theorem v286413_295363 : reciprocal 286413 295363 = 2402900 :=
  recip_join (by decide) (by decide) v286413_290888 v290888_295363

private theorem v295363_296481 : reciprocal 295363 296481 = 280424 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v296481_297600 : reciprocal 296481 297600 = 292892 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v295363_297600 : reciprocal 295363 297600 = 573316 :=
  recip_join (by decide) (by decide) v295363_296481 v296481_297600

private theorem v297600_298719 : reciprocal 297600 298719 = 295111 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v298719_299838 : reciprocal 298719 299838 = 273953 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v297600_299838 : reciprocal 297600 299838 = 569064 :=
  recip_join (by decide) (by decide) v297600_298719 v298719_299838

private theorem v295363_299838 : reciprocal 295363 299838 = 1142380 :=
  recip_join (by decide) (by decide) v295363_297600 v297600_299838

private theorem v299838_300957 : reciprocal 299838 300957 = 312855 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v300957_302076 : reciprocal 300957 302076 = 298454 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v299838_302076 : reciprocal 299838 302076 = 611309 :=
  recip_join (by decide) (by decide) v299838_300957 v300957_302076

private theorem v302076_303195 : reciprocal 302076 303195 = 287385 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v303195_304314 : reciprocal 303195 304314 = 306136 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v302076_304314 : reciprocal 302076 304314 = 593521 :=
  recip_join (by decide) (by decide) v302076_303195 v303195_304314

private theorem v299838_304314 : reciprocal 299838 304314 = 1204830 :=
  recip_join (by decide) (by decide) v299838_302076 v302076_304314

private theorem v295363_304314 : reciprocal 295363 304314 = 2347210 :=
  recip_join (by decide) (by decide) v295363_299838 v299838_304314

private theorem v286413_304314 : reciprocal 286413 304314 = 4750110 :=
  recip_join (by decide) (by decide) v286413_295363 v295363_304314

private theorem v304314_305502 : reciprocal 304314 305502 = 347587 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v305502_306691 : reciprocal 305502 306691 = 297234 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v304314_306691 : reciprocal 304314 306691 = 644821 :=
  recip_join (by decide) (by decide) v304314_305502 v305502_306691

private theorem v306691_307880 : reciprocal 306691 307880 = 309142 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v307880_309069 : reciprocal 307880 309069 = 285206 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v306691_309069 : reciprocal 306691 309069 = 594348 :=
  recip_join (by decide) (by decide) v306691_307880 v307880_309069

private theorem v304314_309069 : reciprocal 304314 309069 = 1239169 :=
  recip_join (by decide) (by decide) v304314_306691 v306691_309069

private theorem v309069_310257 : reciprocal 309069 310257 = 300305 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v310257_311446 : reciprocal 310257 311446 = 289500 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v309069_311446 : reciprocal 309069 311446 = 589805 :=
  recip_join (by decide) (by decide) v309069_310257 v310257_311446

private theorem v311446_312635 : reciprocal 311446 312635 = 304370 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v312635_313824 : reciprocal 312635 313824 = 303241 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v311446_313824 : reciprocal 311446 313824 = 607611 :=
  recip_join (by decide) (by decide) v311446_312635 v312635_313824

private theorem v309069_313824 : reciprocal 309069 313824 = 1197416 :=
  recip_join (by decide) (by decide) v309069_311446 v311446_313824

private theorem v304314_313824 : reciprocal 304314 313824 = 2436585 :=
  recip_join (by decide) (by decide) v304314_309069 v309069_313824

private theorem v313824_315012 : reciprocal 313824 315012 = 308498 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v315012_316201 : reciprocal 315012 316201 = 291451 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v313824_316201 : reciprocal 313824 316201 = 599949 :=
  recip_join (by decide) (by decide) v313824_315012 v315012_316201

private theorem v316201_317390 : reciprocal 316201 317390 = 312462 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v317390_318579 : reciprocal 317390 318579 = 311295 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v316201_318579 : reciprocal 316201 318579 = 623757 :=
  recip_join (by decide) (by decide) v316201_317390 v317390_318579

private theorem v313824_318579 : reciprocal 313824 318579 = 1223706 :=
  recip_join (by decide) (by decide) v313824_316201 v316201_318579

private theorem v318579_319767 : reciprocal 318579 319767 = 325778 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v319767_320956 : reciprocal 319767 320956 = 299612 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v318579_320956 : reciprocal 318579 320956 = 625390 :=
  recip_join (by decide) (by decide) v318579_319767 v319767_320956

private theorem v320956_322145 : reciprocal 320956 322145 = 295371 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v322145_323334 : reciprocal 322145 323334 = 269544 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v320956_323334 : reciprocal 320956 323334 = 564915 :=
  recip_join (by decide) (by decide) v320956_322145 v322145_323334

private theorem v318579_323334 : reciprocal 318579 323334 = 1190305 :=
  recip_join (by decide) (by decide) v318579_320956 v320956_323334

private theorem v313824_323334 : reciprocal 313824 323334 = 2414011 :=
  recip_join (by decide) (by decide) v313824_318579 v318579_323334

private theorem v304314_323334 : reciprocal 304314 323334 = 4850596 :=
  recip_join (by decide) (by decide) v304314_313824 v313824_323334

private theorem v323334_324597 : reciprocal 323334 324597 = 311703 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v324597_325860 : reciprocal 324597 325860 = 328957 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v323334_325860 : reciprocal 323334 325860 = 640660 :=
  recip_join (by decide) (by decide) v323334_324597 v324597_325860

private theorem v325860_327123 : reciprocal 325860 327123 = 290946 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v327123_328386 : reciprocal 327123 328386 = 332522 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v325860_328386 : reciprocal 325860 328386 = 623468 :=
  recip_join (by decide) (by decide) v325860_327123 v327123_328386

private theorem v323334_328386 : reciprocal 323334 328386 = 1264128 :=
  recip_join (by decide) (by decide) v323334_325860 v325860_328386

private theorem v328386_329649 : reciprocal 328386 329649 = 285625 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v329649_330912 : reciprocal 329649 330912 = 317861 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v328386_330912 : reciprocal 328386 330912 = 603486 :=
  recip_join (by decide) (by decide) v328386_329649 v329649_330912

private theorem v330912_332175 : reciprocal 330912 332175 = 295525 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v332175_333438 : reciprocal 332175 333438 = 288404 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v330912_333438 : reciprocal 330912 333438 = 583929 :=
  recip_join (by decide) (by decide) v330912_332175 v332175_333438

private theorem v328386_333438 : reciprocal 328386 333438 = 1187415 :=
  recip_join (by decide) (by decide) v328386_330912 v330912_333438

private theorem v323334_333438 : reciprocal 323334 333438 = 2451543 :=
  recip_join (by decide) (by decide) v323334_328386 v328386_333438

private theorem v333438_334701 : reciprocal 333438 334701 = 296303 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v334701_335964 : reciprocal 334701 335964 = 295192 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v333438_335964 : reciprocal 333438 335964 = 591495 :=
  recip_join (by decide) (by decide) v333438_334701 v334701_335964

private theorem v335964_337227 : reciprocal 335964 337227 = 302970 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v337227_338490 : reciprocal 337227 338490 = 316617 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v335964_338490 : reciprocal 335964 338490 = 619587 :=
  recip_join (by decide) (by decide) v335964_337227 v337227_338490

private theorem v333438_338490 : reciprocal 333438 338490 = 1211082 :=
  recip_join (by decide) (by decide) v333438_335964 v335964_338490

private theorem v338490_339753 : reciprocal 338490 339753 = 253541 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v339753_341016 : reciprocal 339753 341016 = 290776 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v338490_341016 : reciprocal 338490 341016 = 544317 :=
  recip_join (by decide) (by decide) v338490_339753 v339753_341016

private theorem v341016_342279 : reciprocal 341016 342279 = 289724 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v342279_343543 : reciprocal 342279 343543 = 282836 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v341016_343543 : reciprocal 341016 343543 = 572560 :=
  recip_join (by decide) (by decide) v341016_342279 v342279_343543

private theorem v338490_343543 : reciprocal 338490 343543 = 1116877 :=
  recip_join (by decide) (by decide) v338490_341016 v341016_343543

private theorem v333438_343543 : reciprocal 333438 343543 = 2327959 :=
  recip_join (by decide) (by decide) v333438_338490 v338490_343543

private theorem v323334_343543 : reciprocal 323334 343543 = 4779502 :=
  recip_join (by decide) (by decide) v323334_333438 v333438_343543

private theorem v343543_344885 : reciprocal 343543 344885 = 310816 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v344885_346227 : reciprocal 344885 346227 = 306684 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v343543_346227 : reciprocal 343543 346227 = 617500 :=
  recip_join (by decide) (by decide) v343543_344885 v344885_346227

private theorem v346227_347569 : reciprocal 346227 347569 = 308417 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v347569_348911 : reciprocal 347569 348911 = 301474 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v346227_348911 : reciprocal 346227 348911 = 609891 :=
  recip_join (by decide) (by decide) v346227_347569 v347569_348911

private theorem v343543_348911 : reciprocal 343543 348911 = 1227391 :=
  recip_join (by decide) (by decide) v343543_346227 v346227_348911

private theorem v348911_350253 : reciprocal 348911 350253 = 306032 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v350253_351595 : reciprocal 350253 351595 = 304836 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v348911_351595 : reciprocal 348911 351595 = 610868 :=
  recip_join (by decide) (by decide) v348911_350253 v350253_351595

private theorem v351595_352937 : reciprocal 351595 352937 = 306533 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v352937_354279 : reciprocal 352937 354279 = 302519 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v351595_354279 : reciprocal 351595 354279 = 609052 :=
  recip_join (by decide) (by decide) v351595_352937 v352937_354279

private theorem v348911_354279 : reciprocal 348911 354279 = 1219920 :=
  recip_join (by decide) (by decide) v348911_351595 v351595_354279

private theorem v343543_354279 : reciprocal 343543 354279 = 2447311 :=
  recip_join (by decide) (by decide) v343543_348911 v348911_354279

private theorem v354279_355621 : reciprocal 354279 355621 = 312681 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v355621_356963 : reciprocal 355621 356963 = 255379 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v354279_356963 : reciprocal 354279 356963 = 568060 :=
  recip_join (by decide) (by decide) v354279_355621 v355621_356963

private theorem v356963_358305 : reciprocal 356963 358305 = 304723 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v358305_359647 : reciprocal 358305 359647 = 309149 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v356963_359647 : reciprocal 356963 359647 = 613872 :=
  recip_join (by decide) (by decide) v356963_358305 v358305_359647

private theorem v354279_359647 : reciprocal 354279 359647 = 1181932 :=
  recip_join (by decide) (by decide) v354279_356963 v356963_359647

private theorem v359647_360989 : reciprocal 359647 360989 = 238618 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v360989_362331 : reciprocal 360989 362331 = 293032 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v359647_362331 : reciprocal 359647 362331 = 531650 :=
  recip_join (by decide) (by decide) v359647_360989 v360989_362331

private theorem v362331_363673 : reciprocal 362331 363673 = 291946 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v363673_365015 : reciprocal 363673 365015 = 290883 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v362331_365015 : reciprocal 362331 365015 = 582829 :=
  recip_join (by decide) (by decide) v362331_363673 v363673_365015

private theorem v359647_365015 : reciprocal 359647 365015 = 1114479 :=
  recip_join (by decide) (by decide) v359647_362331 v362331_365015

private theorem v354279_365015 : reciprocal 354279 365015 = 2296411 :=
  recip_join (by decide) (by decide) v354279_359647 v359647_365015

private theorem v343543_365015 : reciprocal 343543 365015 = 4743722 :=
  recip_join (by decide) (by decide) v343543_354279 v354279_365015

private theorem v365015_366440 : reciprocal 365015 366440 = 322569 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v366440_367866 : reciprocal 366440 367866 = 313138 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v365015_367866 : reciprocal 365015 367866 = 635707 :=
  recip_join (by decide) (by decide) v365015_366440 v366440_367866

private theorem v367866_369292 : reciprocal 367866 369292 = 276687 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v369292_370718 : reciprocal 369292 370718 = 272873 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v367866_370718 : reciprocal 367866 370718 = 549560 :=
  recip_join (by decide) (by decide) v367866_369292 v369292_370718

private theorem v365015_370718 : reciprocal 365015 370718 = 1185267 :=
  recip_join (by decide) (by decide) v365015_367866 v367866_370718

private theorem v370718_372144 : reciprocal 370718 372144 = 271850 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v372144_373570 : reciprocal 372144 373570 = 308368 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v370718_373570 : reciprocal 370718 373570 = 580218 :=
  recip_join (by decide) (by decide) v370718_372144 v372144_373570

private theorem v373570_374996 : reciprocal 373570 374996 = 293801 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v374996_376422 : reciprocal 374996 376422 = 303419 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v373570_376422 : reciprocal 373570 376422 = 597220 :=
  recip_join (by decide) (by decide) v373570_374996 v374996_376422

private theorem v370718_376422 : reciprocal 370718 376422 = 1177438 :=
  recip_join (by decide) (by decide) v370718_373570 v373570_376422

private theorem v365015_376422 : reciprocal 365015 376422 = 2362705 :=
  recip_join (by decide) (by decide) v365015_370718 v370718_376422

private theorem v376422_377847 : reciprocal 376422 377847 = 304885 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v377847_379273 : reciprocal 377847 379273 = 274655 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v376422_379273 : reciprocal 376422 379273 = 579540 :=
  recip_join (by decide) (by decide) v376422_377847 v377847_379273

private theorem v379273_380699 : reciprocal 379273 380699 = 294726 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v380699_382125 : reciprocal 380699 382125 = 285733 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v379273_382125 : reciprocal 379273 382125 = 580459 :=
  recip_join (by decide) (by decide) v379273_380699 v380699_382125

private theorem v376422_382125 : reciprocal 376422 382125 = 1159999 :=
  recip_join (by decide) (by decide) v376422_379273 v379273_382125

private theorem v382125_383551 : reciprocal 382125 383551 = 276809 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v383551_384977 : reciprocal 383551 384977 = 304438 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v382125_384977 : reciprocal 382125 384977 = 581247 :=
  recip_join (by decide) (by decide) v382125_383551 v383551_384977

private theorem v384977_386403 : reciprocal 384977 386403 = 300687 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v386403_387829 : reciprocal 386403 387829 = 258278 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v384977_387829 : reciprocal 384977 387829 = 558965 :=
  recip_join (by decide) (by decide) v384977_386403 v386403_387829

private theorem v382125_387829 : reciprocal 382125 387829 = 1140212 :=
  recip_join (by decide) (by decide) v382125_384977 v384977_387829

private theorem v376422_387829 : reciprocal 376422 387829 = 2300211 :=
  recip_join (by decide) (by decide) v376422_382125 v382125_387829

private theorem v365015_387829 : reciprocal 365015 387829 = 4662916 :=
  recip_join (by decide) (by decide) v365015_376422 v376422_387829

private theorem v387829_389344 : reciprocal 387829 389344 = 293300 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v389344_390859 : reciprocal 389344 390859 = 322930 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v387829_390859 : reciprocal 387829 390859 = 616230 :=
  recip_join (by decide) (by decide) v387829_389344 v389344_390859

private theorem v390859_392374 : reciprocal 390859 392374 = 324207 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v392374_393889 : reciprocal 392374 393889 = 322963 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v390859_393889 : reciprocal 390859 393889 = 647170 :=
  recip_join (by decide) (by decide) v390859_392374 v392374_393889

private theorem v387829_393889 : reciprocal 387829 393889 = 1263400 :=
  recip_join (by decide) (by decide) v387829_390859 v390859_393889

private theorem v393889_395404 : reciprocal 393889 395404 = 293860 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v395404_396919 : reciprocal 395404 396919 = 267525 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v393889_396919 : reciprocal 393889 396919 = 561385 :=
  recip_join (by decide) (by decide) v393889_395404 v395404_396919

private theorem v396919_398434 : reciprocal 396919 398434 = 309233 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v398434_399949 : reciprocal 398434 399949 = 300541 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v396919_399949 : reciprocal 396919 399949 = 609774 :=
  recip_join (by decide) (by decide) v396919_398434 v398434_399949

private theorem v393889_399949 : reciprocal 393889 399949 = 1171159 :=
  recip_join (by decide) (by decide) v393889_396919 v396919_399949

private theorem v387829_399949 : reciprocal 387829 399949 = 2434559 :=
  recip_join (by decide) (by decide) v387829_393889 v393889_399949

private theorem v399949_401464 : reciprocal 399949 401464 = 266989 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v401464_402979 : reciprocal 401464 402979 = 280871 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v399949_402979 : reciprocal 399949 402979 = 547860 :=
  recip_join (by decide) (by decide) v399949_401464 v401464_402979

private theorem v402979_404494 : reciprocal 402979 404494 = 289724 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v404494_406009 : reciprocal 404494 406009 = 276274 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v402979_406009 : reciprocal 402979 406009 = 565998 :=
  recip_join (by decide) (by decide) v402979_404494 v404494_406009

private theorem v399949_406009 : reciprocal 399949 406009 = 1113858 :=
  recip_join (by decide) (by decide) v399949_402979 v402979_406009

private theorem v406009_407524 : reciprocal 406009 407524 = 265432 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v407524_409039 : reciprocal 407524 409039 = 301202 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v406009_409039 : reciprocal 406009 409039 = 566634 :=
  recip_join (by decide) (by decide) v406009_407524 v407524_409039

private theorem v409039_410554 : reciprocal 409039 410554 = 295191 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v410554_412069 : reciprocal 410554 412069 = 291668 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v409039_412069 : reciprocal 409039 412069 = 586859 :=
  recip_join (by decide) (by decide) v409039_410554 v410554_412069

private theorem v406009_412069 : reciprocal 406009 412069 = 1153493 :=
  recip_join (by decide) (by decide) v406009_409039 v409039_412069

private theorem v399949_412069 : reciprocal 399949 412069 = 2267351 :=
  recip_join (by decide) (by decide) v399949_406009 v406009_412069

private theorem v387829_412069 : reciprocal 387829 412069 = 4701910 :=
  recip_join (by decide) (by decide) v387829_399949 v399949_412069

private theorem v412069_412873 : reciprocal 412069 412873 = 138178 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v412873_413678 : reciprocal 412873 413678 = 130644 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v412069_413678 : reciprocal 412069 413678 = 268822 :=
  recip_join (by decide) (by decide) v412069_412873 v412873_413678

private theorem v413678_414483 : reciprocal 413678 414483 = 159353 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v414483_415288 : reciprocal 414483 415288 = 171100 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v413678_415288 : reciprocal 413678 415288 = 330453 :=
  recip_join (by decide) (by decide) v413678_414483 v414483_415288

private theorem v412069_415288 : reciprocal 412069 415288 = 599275 :=
  recip_join (by decide) (by decide) v412069_413678 v413678_415288

private theorem v415288_416092 : reciprocal 415288 416092 = 146706 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v416092_416897 : reciprocal 416092 416897 = 139230 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v415288_416897 : reciprocal 415288 416897 = 285936 :=
  recip_join (by decide) (by decide) v415288_416092 v416092_416897

private theorem v416897_417702 : reciprocal 416897 417702 = 143745 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v417702_418507 : reciprocal 417702 418507 = 162609 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v416897_418507 : reciprocal 416897 418507 = 306354 :=
  recip_join (by decide) (by decide) v416897_417702 v417702_418507

private theorem v415288_418507 : reciprocal 415288 418507 = 592290 :=
  recip_join (by decide) (by decide) v415288_416897 v416897_418507

private theorem v412069_418507 : reciprocal 412069 418507 = 1191565 :=
  recip_join (by decide) (by decide) v412069_415288 v415288_418507

private theorem v418507_419311 : reciprocal 418507 419311 = 152742 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v419311_420116 : reciprocal 419311 420116 = 147696 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v418507_420116 : reciprocal 418507 420116 = 300438 :=
  recip_join (by decide) (by decide) v418507_419311 v419311_420116

private theorem v420116_420921 : reciprocal 420116 420921 = 147409 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v420921_421726 : reciprocal 420921 421726 = 149490 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v420116_421726 : reciprocal 420116 421726 = 296899 :=
  recip_join (by decide) (by decide) v420116_420921 v420921_421726

private theorem v418507_421726 : reciprocal 418507 421726 = 597337 :=
  recip_join (by decide) (by decide) v418507_420116 v420116_421726

private theorem v421726_422531 : reciprocal 421726 422531 = 130267 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v422531_423336 : reciprocal 422531 423336 = 163103 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v421726_423336 : reciprocal 421726 423336 = 293370 :=
  recip_join (by decide) (by decide) v421726_422531 v422531_423336

private theorem v423336_424141 : reciprocal 423336 424141 = 153358 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v424141_424946 : reciprocal 424141 424946 = 150712 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v423336_424946 : reciprocal 423336 424946 = 304070 :=
  recip_join (by decide) (by decide) v423336_424141 v424141_424946

private theorem v421726_424946 : reciprocal 421726 424946 = 597440 :=
  recip_join (by decide) (by decide) v421726_423336 v423336_424946

private theorem v418507_424946 : reciprocal 418507 424946 = 1194777 :=
  recip_join (by decide) (by decide) v418507_421726 v421726_424946

private theorem v412069_424946 : reciprocal 412069 424946 = 2386342 :=
  recip_join (by decide) (by decide) v412069_418507 v418507_424946

private theorem v424946_425750 : reciprocal 424946 425750 = 131636 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v425750_426555 : reciprocal 425750 426555 = 131390 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v424946_426555 : reciprocal 424946 426555 = 263026 :=
  recip_join (by decide) (by decide) v424946_425750 v425750_426555

private theorem v426555_427360 : reciprocal 426555 427360 = 147527 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v427360_428165 : reciprocal 427360 428165 = 151917 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v426555_428165 : reciprocal 426555 428165 = 299444 :=
  recip_join (by decide) (by decide) v426555_427360 v427360_428165

private theorem v424946_428165 : reciprocal 424946 428165 = 562470 :=
  recip_join (by decide) (by decide) v424946_426555 v426555_428165

private theorem v428165_428970 : reciprocal 428165 428970 = 130642 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v428970_429775 : reciprocal 428970 429775 = 155999 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v428165_429775 : reciprocal 428165 429775 = 286641 :=
  recip_join (by decide) (by decide) v428165_428970 v428970_429775

private theorem v429775_430580 : reciprocal 429775 430580 = 139459 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v430580_431385 : reciprocal 430580 431385 = 164706 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v429775_431385 : reciprocal 429775 431385 = 304165 :=
  recip_join (by decide) (by decide) v429775_430580 v430580_431385

private theorem v428165_431385 : reciprocal 428165 431385 = 590806 :=
  recip_join (by decide) (by decide) v428165_429775 v429775_431385

private theorem v424946_431385 : reciprocal 424946 431385 = 1153276 :=
  recip_join (by decide) (by decide) v424946_428165 v428165_431385

private theorem v431385_432189 : reciprocal 431385 432189 = 152806 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v432189_432994 : reciprocal 432189 432994 = 150226 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v431385_432994 : reciprocal 431385 432994 = 303032 :=
  recip_join (by decide) (by decide) v431385_432189 v432189_432994

private theorem v432994_433799 : reciprocal 432994 433799 = 154564 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v433799_434604 : reciprocal 433799 434604 = 145055 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v432994_434604 : reciprocal 432994 434604 = 299619 :=
  recip_join (by decide) (by decide) v432994_433799 v433799_434604

private theorem v431385_434604 : reciprocal 431385 434604 = 602651 :=
  recip_join (by decide) (by decide) v431385_432994 v432994_434604

private theorem v434604_435409 : reciprocal 434604 435409 = 153982 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v435409_436214 : reciprocal 435409 436214 = 146825 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v434604_436214 : reciprocal 434604 436214 = 300807 :=
  recip_join (by decide) (by decide) v434604_435409 v435409_436214

private theorem v436214_437019 : reciprocal 436214 437019 = 137393 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v437019_437824 : reciprocal 437019 437824 = 132564 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v436214_437824 : reciprocal 436214 437824 = 269957 :=
  recip_join (by decide) (by decide) v436214_437019 v437019_437824

private theorem v434604_437824 : reciprocal 434604 437824 = 570764 :=
  recip_join (by decide) (by decide) v434604_436214 v436214_437824

private theorem v431385_437824 : reciprocal 431385 437824 = 1173415 :=
  recip_join (by decide) (by decide) v431385_434604 v434604_437824

private theorem v424946_437824 : reciprocal 424946 437824 = 2326691 :=
  recip_join (by decide) (by decide) v424946_431385 v431385_437824

private theorem v412069_437824 : reciprocal 412069 437824 = 4713033 :=
  recip_join (by decide) (by decide) v412069_424946 v424946_437824

private theorem v437824_438679 : reciprocal 437824 438679 = 139146 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v438679_439534 : reciprocal 438679 439534 = 134336 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v437824_439534 : reciprocal 437824 439534 = 273482 :=
  recip_join (by decide) (by decide) v437824_438679 v438679_439534

private theorem v439534_440389 : reciprocal 439534 440389 = 159071 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v440389_441244 : reciprocal 440389 441244 = 158764 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v439534_441244 : reciprocal 439534 441244 = 317835 :=
  recip_join (by decide) (by decide) v439534_440389 v440389_441244

private theorem v437824_441244 : reciprocal 437824 441244 = 591317 :=
  recip_join (by decide) (by decide) v437824_439534 v439534_441244

private theorem v441244_442099 : reciprocal 441244 442099 = 140342 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v442099_442954 : reciprocal 442099 442954 = 153633 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v441244_442954 : reciprocal 441244 442954 = 293975 :=
  recip_join (by decide) (by decide) v441244_442099 v442099_442954

private theorem v442954_443809 : reciprocal 442954 443809 = 175897 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v443809_444665 : reciprocal 443809 444665 = 162038 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v442954_444665 : reciprocal 442954 444665 = 337935 :=
  recip_join (by decide) (by decide) v442954_443809 v443809_444665

private theorem v441244_444665 : reciprocal 441244 444665 = 631910 :=
  recip_join (by decide) (by decide) v441244_442954 v442954_444665

private theorem v437824_444665 : reciprocal 437824 444665 = 1223227 :=
  recip_join (by decide) (by decide) v437824_441244 v441244_444665

private theorem v444665_445520 : reciprocal 444665 445520 = 137027 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v445520_446375 : reciprocal 445520 446375 = 136758 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v444665_446375 : reciprocal 444665 446375 = 273785 :=
  recip_join (by decide) (by decide) v444665_445520 v445520_446375

private theorem v446375_447230 : reciprocal 446375 447230 = 132020 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v447230_448085 : reciprocal 447230 448085 = 138464 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v446375_448085 : reciprocal 446375 448085 = 270484 :=
  recip_join (by decide) (by decide) v446375_447230 v447230_448085

private theorem v444665_448085 : reciprocal 444665 448085 = 544269 :=
  recip_join (by decide) (by decide) v444665_446375 v446375_448085

private theorem v448085_448940 : reciprocal 448085 448940 = 131516 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v448940_449795 : reciprocal 448940 449795 = 153515 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v448085_449795 : reciprocal 448085 449795 = 285031 :=
  recip_join (by decide) (by decide) v448085_448940 v448940_449795

private theorem v449795_450650 : reciprocal 449795 450650 = 166541 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v450650_451506 : reciprocal 450650 451506 = 144075 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v449795_451506 : reciprocal 449795 451506 = 310616 :=
  recip_join (by decide) (by decide) v449795_450650 v450650_451506

private theorem v448085_451506 : reciprocal 448085 451506 = 595647 :=
  recip_join (by decide) (by decide) v448085_449795 v449795_451506

private theorem v444665_451506 : reciprocal 444665 451506 = 1139916 :=
  recip_join (by decide) (by decide) v444665_448085 v448085_451506

private theorem v437824_451506 : reciprocal 437824 451506 = 2363143 :=
  recip_join (by decide) (by decide) v437824_444665 v444665_451506

private theorem v451506_452361 : reciprocal 451506 452361 = 146017 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v452361_453216 : reciprocal 452361 453216 = 121438 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v451506_453216 : reciprocal 451506 453216 = 267455 :=
  recip_join (by decide) (by decide) v451506_452361 v452361_453216

private theorem v453216_454071 : reciprocal 453216 454071 = 141044 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v454071_454926 : reciprocal 454071 454926 = 134180 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v453216_454926 : reciprocal 453216 454926 = 275224 :=
  recip_join (by decide) (by decide) v453216_454071 v454071_454926

private theorem v451506_454926 : reciprocal 451506 454926 = 542679 :=
  recip_join (by decide) (by decide) v451506_453216 v453216_454926

private theorem v454926_455781 : reciprocal 454926 455781 = 153689 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v455781_456636 : reciprocal 455781 456636 = 142443 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v454926_456636 : reciprocal 454926 456636 = 296132 :=
  recip_join (by decide) (by decide) v454926_455781 v455781_456636

private theorem v456636_457491 : reciprocal 456636 457491 = 148739 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v457491_458347 : reciprocal 457491 458347 = 126635 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v456636_458347 : reciprocal 456636 458347 = 275374 :=
  recip_join (by decide) (by decide) v456636_457491 v457491_458347

private theorem v454926_458347 : reciprocal 454926 458347 = 571506 :=
  recip_join (by decide) (by decide) v454926_456636 v456636_458347

private theorem v451506_458347 : reciprocal 451506 458347 = 1114185 :=
  recip_join (by decide) (by decide) v451506_454926 v454926_458347

private theorem v458347_459202 : reciprocal 458347 459202 = 143824 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v459202_460057 : reciprocal 459202 460057 = 123998 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v458347_460057 : reciprocal 458347 460057 = 267822 :=
  recip_join (by decide) (by decide) v458347_459202 v459202_460057

private theorem v460057_460912 : reciprocal 460057 460912 = 136787 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v460912_461767 : reciprocal 460912 461767 = 143041 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v460057_461767 : reciprocal 460057 461767 = 279828 :=
  recip_join (by decide) (by decide) v460057_460912 v460912_461767

private theorem v458347_461767 : reciprocal 458347 461767 = 547650 :=
  recip_join (by decide) (by decide) v458347_460057 v460057_461767

private theorem v461767_462622 : reciprocal 461767 462622 = 127612 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v462622_463477 : reciprocal 462622 463477 = 136024 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v461767_463477 : reciprocal 461767 463477 = 263636 :=
  recip_join (by decide) (by decide) v461767_462622 v462622_463477

private theorem v463477_464332 : reciprocal 463477 464332 = 155162 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v464332_465188 : reciprocal 464332 465188 = 165620 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v463477_465188 : reciprocal 463477 465188 = 320782 :=
  recip_join (by decide) (by decide) v463477_464332 v464332_465188

private theorem v461767_465188 : reciprocal 461767 465188 = 584418 :=
  recip_join (by decide) (by decide) v461767_463477 v463477_465188

private theorem v458347_465188 : reciprocal 458347 465188 = 1132068 :=
  recip_join (by decide) (by decide) v458347_461767 v461767_465188

private theorem v451506_465188 : reciprocal 451506 465188 = 2246253 :=
  recip_join (by decide) (by decide) v451506_458347 v458347_465188

private theorem v437824_465188 : reciprocal 437824 465188 = 4609396 :=
  recip_join (by decide) (by decide) v437824_451506 v451506_465188

private theorem v465188_466096 : reciprocal 465188 466096 = 137403 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v466096_467005 : reciprocal 466096 467005 = 126431 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v465188_467005 : reciprocal 465188 467005 = 263834 :=
  recip_join (by decide) (by decide) v465188_466096 v466096_467005

private theorem v467005_467913 : reciprocal 467005 467913 = 164671 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v467913_468822 : reciprocal 467913 468822 = 162223 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v467005_468822 : reciprocal 467005 468822 = 326894 :=
  recip_join (by decide) (by decide) v467005_467913 v467913_468822

private theorem v465188_468822 : reciprocal 465188 468822 = 590728 :=
  recip_join (by decide) (by decide) v465188_467005 v467005_468822

private theorem v468822_469730 : reciprocal 468822 469730 = 138478 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v469730_470639 : reciprocal 469730 470639 = 165842 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v468822_470639 : reciprocal 468822 470639 = 304320 :=
  recip_join (by decide) (by decide) v468822_469730 v469730_470639

private theorem v470639_471547 : reciprocal 470639 471547 = 148555 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v471547_472456 : reciprocal 471547 472456 = 154631 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v470639_472456 : reciprocal 470639 472456 = 303186 :=
  recip_join (by decide) (by decide) v470639_471547 v471547_472456

private theorem v468822_472456 : reciprocal 468822 472456 = 607506 :=
  recip_join (by decide) (by decide) v468822_470639 v470639_472456

private theorem v465188_472456 : reciprocal 465188 472456 = 1198234 :=
  recip_join (by decide) (by decide) v465188_468822 v468822_472456

private theorem v472456_473364 : reciprocal 472456 473364 = 135299 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v473364_474273 : reciprocal 473364 474273 = 154033 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v472456_474273 : reciprocal 472456 474273 = 289332 :=
  recip_join (by decide) (by decide) v472456_473364 v473364_474273

private theorem v474273_475181 : reciprocal 474273 475181 = 151630 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v475181_476090 : reciprocal 475181 476090 = 174452 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v474273_476090 : reciprocal 474273 476090 = 326082 :=
  recip_join (by decide) (by decide) v474273_475181 v475181_476090

private theorem v472456_476090 : reciprocal 472456 476090 = 615414 :=
  recip_join (by decide) (by decide) v472456_474273 v474273_476090

private theorem v476090_476998 : reciprocal 476090 476998 = 136365 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v476998_477907 : reciprocal 476998 477907 = 131912 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v476090_477907 : reciprocal 476090 477907 = 268277 :=
  recip_join (by decide) (by decide) v476090_476998 v476998_477907

private theorem v477907_478816 : reciprocal 477907 478816 = 152560 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v478816_479725 : reciprocal 478816 479725 = 139774 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v477907_479725 : reciprocal 477907 479725 = 292334 :=
  recip_join (by decide) (by decide) v477907_478816 v478816_479725

private theorem v476090_479725 : reciprocal 476090 479725 = 560611 :=
  recip_join (by decide) (by decide) v476090_477907 v477907_479725

private theorem v472456_479725 : reciprocal 472456 479725 = 1176025 :=
  recip_join (by decide) (by decide) v472456_476090 v476090_479725

private theorem v465188_479725 : reciprocal 465188 479725 = 2374259 :=
  recip_join (by decide) (by decide) v465188_472456 v472456_479725

private theorem v479725_480633 : reciprocal 479725 480633 = 156157 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v480633_481542 : reciprocal 480633 481542 = 141312 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v479725_481542 : reciprocal 479725 481542 = 297469 :=
  recip_join (by decide) (by decide) v479725_480633 v480633_481542

private theorem v481542_482450 : reciprocal 481542 482450 = 147264 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v482450_483359 : reciprocal 482450 483359 = 142855 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v481542_483359 : reciprocal 481542 483359 = 290119 :=
  recip_join (by decide) (by decide) v481542_482450 v482450_483359

private theorem v479725_483359 : reciprocal 479725 483359 = 587588 :=
  recip_join (by decide) (by decide) v479725_481542 v481542_483359

private theorem v483359_484267 : reciprocal 483359 484267 = 148786 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v484267_485176 : reciprocal 484267 485176 = 121690 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v483359_485176 : reciprocal 483359 485176 = 270476 :=
  recip_join (by decide) (by decide) v483359_484267 v484267_485176

private theorem v485176_486085 : reciprocal 485176 486085 = 113221 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v486085_486994 : reciprocal 486085 486994 = 154113 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v485176_486994 : reciprocal 485176 486994 = 267334 :=
  recip_join (by decide) (by decide) v485176_486085 v486085_486994

private theorem v483359_486994 : reciprocal 483359 486994 = 537810 :=
  recip_join (by decide) (by decide) v483359_485176 v485176_486994

private theorem v479725_486994 : reciprocal 479725 486994 = 1125398 :=
  recip_join (by decide) (by decide) v479725_483359 v483359_486994

private theorem v486994_487902 : reciprocal 486994 487902 = 149716 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v487902_488811 : reciprocal 487902 488811 = 153535 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v486994_488811 : reciprocal 486994 488811 = 303251 :=
  recip_join (by decide) (by decide) v486994_487902 v487902_488811

private theorem v488811_489719 : reciprocal 488811 489719 = 136906 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v489719_490628 : reciprocal 489719 490628 = 152965 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v488811_490628 : reciprocal 488811 490628 = 289871 :=
  recip_join (by decide) (by decide) v488811_489719 v489719_490628

private theorem v486994_490628 : reciprocal 486994 490628 = 593122 :=
  recip_join (by decide) (by decide) v486994_488811 v488811_490628

private theorem v490628_491536 : reciprocal 490628 491536 = 138427 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v491536_492445 : reciprocal 491536 492445 = 130062 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v490628_492445 : reciprocal 490628 492445 = 268489 :=
  recip_join (by decide) (by decide) v490628_491536 v491536_492445

private theorem v492445_493354 : reciprocal 492445 493354 = 146030 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v493354_494263 : reciprocal 493354 494263 = 135646 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v492445_494263 : reciprocal 492445 494263 = 281676 :=
  recip_join (by decide) (by decide) v492445_493354 v493354_494263

private theorem v490628_494263 : reciprocal 490628 494263 = 550165 :=
  recip_join (by decide) (by decide) v490628_492445 v492445_494263

private theorem v486994_494263 : reciprocal 486994 494263 = 1143287 :=
  recip_join (by decide) (by decide) v486994_490628 v490628_494263

private theorem v479725_494263 : reciprocal 479725 494263 = 2268685 :=
  recip_join (by decide) (by decide) v479725_486994 v486994_494263

private theorem v465188_494263 : reciprocal 465188 494263 = 4642944 :=
  recip_join (by decide) (by decide) v465188_479725 v479725_494263

private theorem v494263_495228 : reciprocal 494263 495228 = 159642 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v495228_496193 : reciprocal 495228 496193 = 161351 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v494263_496193 : reciprocal 494263 496193 = 320993 :=
  recip_join (by decide) (by decide) v494263_495228 v495228_496193

private theorem v496193_497158 : reciprocal 496193 497158 = 140901 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v497158_498124 : reciprocal 497158 498124 = 152683 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v496193_498124 : reciprocal 496193 498124 = 293584 :=
  recip_join (by decide) (by decide) v496193_497158 v497158_498124

private theorem v494263_498124 : reciprocal 494263 498124 = 614577 :=
  recip_join (by decide) (by decide) v494263_496193 v496193_498124

private theorem v498124_499089 : reciprocal 498124 499089 = 140349 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v499089_500055 : reciprocal 499089 500055 = 156106 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v498124_500055 : reciprocal 498124 500055 = 296455 :=
  recip_join (by decide) (by decide) v498124_499089 v499089_500055

private theorem v500055_501020 : reciprocal 500055 501020 = 157795 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v501020_501986 : reciprocal 501020 501986 = 139555 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v500055_501986 : reciprocal 500055 501986 = 297350 :=
  recip_join (by decide) (by decide) v500055_501020 v501020_501986

private theorem v498124_501986 : reciprocal 498124 501986 = 593805 :=
  recip_join (by decide) (by decide) v498124_500055 v500055_501986

private theorem v494263_501986 : reciprocal 494263 501986 = 1208382 :=
  recip_join (by decide) (by decide) v494263_498124 v498124_501986

private theorem v501986_502951 : reciprocal 501986 502951 = 131317 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v502951_503916 : reciprocal 502951 503916 = 137017 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v501986_503916 : reciprocal 501986 503916 = 268334 :=
  recip_join (by decide) (by decide) v501986_502951 v502951_503916

private theorem v503916_504881 : reciprocal 503916 504881 = 146675 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v504881_505847 : reciprocal 504881 505847 = 166180 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v503916_505847 : reciprocal 503916 505847 = 312855 :=
  recip_join (by decide) (by decide) v503916_504881 v504881_505847

private theorem v501986_505847 : reciprocal 501986 505847 = 581189 :=
  recip_join (by decide) (by decide) v501986_503916 v503916_505847

private theorem v505847_506812 : reciprocal 505847 506812 = 140177 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v506812_507778 : reciprocal 506812 507778 = 134010 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v505847_507778 : reciprocal 505847 507778 = 274187 :=
  recip_join (by decide) (by decide) v505847_506812 v506812_507778

private theorem v507778_508743 : reciprocal 507778 508743 = 143599 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v508743_509709 : reciprocal 508743 509709 = 145275 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v507778_509709 : reciprocal 507778 509709 = 288874 :=
  recip_join (by decide) (by decide) v507778_508743 v508743_509709

private theorem v505847_509709 : reciprocal 505847 509709 = 563061 :=
  recip_join (by decide) (by decide) v505847_507778 v507778_509709

private theorem v501986_509709 : reciprocal 501986 509709 = 1144250 :=
  recip_join (by decide) (by decide) v501986_505847 v505847_509709

private theorem v494263_509709 : reciprocal 494263 509709 = 2352632 :=
  recip_join (by decide) (by decide) v494263_501986 v501986_509709

private theorem v509709_510674 : reciprocal 509709 510674 = 143053 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v510674_511639 : reciprocal 510674 511639 = 154502 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v509709_511639 : reciprocal 509709 511639 = 297555 :=
  recip_join (by decide) (by decide) v509709_510674 v510674_511639

private theorem v511639_512604 : reciprocal 511639 512604 = 121027 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v512604_513570 : reciprocal 512604 513570 = 153936 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v511639_513570 : reciprocal 511639 513570 = 274963 :=
  recip_join (by decide) (by decide) v511639_512604 v512604_513570

private theorem v509709_513570 : reciprocal 509709 513570 = 572518 :=
  recip_join (by decide) (by decide) v509709_511639 v511639_513570

private theorem v513570_514535 : reciprocal 513570 514535 = 145858 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v514535_515501 : reciprocal 514535 515501 = 120366 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v513570_515501 : reciprocal 513570 515501 = 266224 :=
  recip_join (by decide) (by decide) v513570_514535 v514535_515501

private theorem v515501_516466 : reciprocal 515501 516466 = 155000 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v516466_517432 : reciprocal 516466 517432 = 158576 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v515501_517432 : reciprocal 515501 517432 = 313576 :=
  recip_join (by decide) (by decide) v515501_516466 v516466_517432

private theorem v513570_517432 : reciprocal 513570 517432 = 579800 :=
  recip_join (by decide) (by decide) v513570_515501 v515501_517432

private theorem v509709_517432 : reciprocal 509709 517432 = 1152318 :=
  recip_join (by decide) (by decide) v509709_513570 v513570_517432

private theorem v517432_518397 : reciprocal 517432 518397 = 148643 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v518397_519362 : reciprocal 518397 519362 = 140644 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v517432_519362 : reciprocal 517432 519362 = 289287 :=
  recip_join (by decide) (by decide) v517432_518397 v518397_519362

private theorem v519362_520327 : reciprocal 519362 520327 = 136548 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v520327_521293 : reciprocal 520327 521293 = 143968 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v519362_521293 : reciprocal 519362 521293 = 280516 :=
  recip_join (by decide) (by decide) v519362_520327 v520327_521293

private theorem v517432_521293 : reciprocal 517432 521293 = 569803 :=
  recip_join (by decide) (by decide) v517432_519362 v519362_521293

private theorem v521293_522258 : reciprocal 521293 522258 = 155201 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v522258_523224 : reciprocal 522258 523224 = 135792 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v521293_523224 : reciprocal 521293 523224 = 290993 :=
  recip_join (by decide) (by decide) v521293_522258 v522258_523224

private theorem v523224_524189 : reciprocal 523224 524189 = 131715 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v524189_525155 : reciprocal 524189 525155 = 139096 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v523224_525155 : reciprocal 523224 525155 = 270811 :=
  recip_join (by decide) (by decide) v523224_524189 v524189_525155

private theorem v521293_525155 : reciprocal 521293 525155 = 561804 :=
  recip_join (by decide) (by decide) v521293_523224 v523224_525155

private theorem v517432_525155 : reciprocal 517432 525155 = 1131607 :=
  recip_join (by decide) (by decide) v517432_521293 v521293_525155

private theorem v509709_525155 : reciprocal 509709 525155 = 2283925 :=
  recip_join (by decide) (by decide) v509709_517432 v517432_525155

private theorem v494263_525155 : reciprocal 494263 525155 = 4636557 :=
  recip_join (by decide) (by decide) v494263_509709 v509709_525155

private theorem v525155_526180 : reciprocal 525155 526180 = 159759 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v526180_527206 : reciprocal 526180 527206 = 161345 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v525155_527206 : reciprocal 525155 527206 = 321104 :=
  recip_join (by decide) (by decide) v525155_526180 v526180_527206

private theorem v527206_528231 : reciprocal 527206 528231 = 140191 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v528231_529257 : reciprocal 528231 529257 = 141798 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v527206_529257 : reciprocal 527206 529257 = 281989 :=
  recip_join (by decide) (by decide) v527206_528231 v528231_529257

private theorem v525155_529257 : reciprocal 525155 529257 = 603093 :=
  recip_join (by decide) (by decide) v525155_527206 v527206_529257

private theorem v529257_530282 : reciprocal 529257 530282 = 149075 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v530282_531308 : reciprocal 530282 531308 = 148794 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v529257_531308 : reciprocal 529257 531308 = 297869 :=
  recip_join (by decide) (by decide) v529257_530282 v530282_531308

private theorem v531308_532334 : reciprocal 531308 532334 = 137221 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v532334_533360 : reciprocal 532334 533360 = 153851 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v531308_533360 : reciprocal 531308 533360 = 291072 :=
  recip_join (by decide) (by decide) v531308_532334 v532334_533360

private theorem v529257_533360 : reciprocal 529257 533360 = 588941 :=
  recip_join (by decide) (by decide) v529257_531308 v531308_533360

private theorem v525155_533360 : reciprocal 525155 533360 = 1192034 :=
  recip_join (by decide) (by decide) v525155_529257 v529257_533360

private theorem v533360_534385 : reciprocal 533360 534385 = 140433 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v534385_535411 : reciprocal 534385 535411 = 130829 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v533360_535411 : reciprocal 533360 535411 = 271262 :=
  recip_join (by decide) (by decide) v533360_534385 v534385_535411

private theorem v535411_536437 : reciprocal 535411 536437 = 143631 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v536437_537463 : reciprocal 536437 537463 = 160136 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v535411_537463 : reciprocal 535411 537463 = 303767 :=
  recip_join (by decide) (by decide) v535411_536437 v536437_537463

private theorem v533360_537463 : reciprocal 533360 537463 = 575029 :=
  recip_join (by decide) (by decide) v533360_535411 v535411_537463

private theorem v537463_538488 : reciprocal 537463 538488 = 133794 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v538488_539514 : reciprocal 538488 539514 = 148379 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v537463_539514 : reciprocal 537463 539514 = 282173 :=
  recip_join (by decide) (by decide) v537463_538488 v538488_539514

private theorem v539514_540540 : reciprocal 539514 540540 = 129585 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v540540_541566 : reciprocal 540540 541566 = 142271 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v539514_541566 : reciprocal 539514 541566 = 271856 :=
  recip_join (by decide) (by decide) v539514_540540 v540540_541566

private theorem v537463_541566 : reciprocal 537463 541566 = 554029 :=
  recip_join (by decide) (by decide) v537463_539514 v539514_541566

private theorem v533360_541566 : reciprocal 533360 541566 = 1129058 :=
  recip_join (by decide) (by decide) v533360_537463 v537463_541566

private theorem v525155_541566 : reciprocal 525155 541566 = 2321092 :=
  recip_join (by decide) (by decide) v525155_533360 v533360_541566

private theorem v541566_542591 : reciprocal 541566 542591 = 151234 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v542591_543617 : reciprocal 542591 543617 = 141730 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v541566_543617 : reciprocal 541566 543617 = 292964 :=
  recip_join (by decide) (by decide) v541566_542591 v542591_543617

private theorem v543617_544643 : reciprocal 543617 544643 = 134134 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v544643_545669 : reciprocal 544643 545669 = 137538 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v543617_545669 : reciprocal 543617 545669 = 271672 :=
  recip_join (by decide) (by decide) v543617_544643 v544643_545669

private theorem v541566_545669 : reciprocal 541566 545669 = 564636 :=
  recip_join (by decide) (by decide) v541566_543617 v543617_545669

private theorem v545669_546694 : reciprocal 545669 546694 = 140937 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v546694_547720 : reciprocal 546694 547720 = 135185 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v545669_547720 : reciprocal 545669 547720 = 276122 :=
  recip_join (by decide) (by decide) v545669_546694 v546694_547720

private theorem v547720_548746 : reciprocal 547720 548746 = 136767 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v548746_549772 : reciprocal 548746 549772 = 160174 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v547720_549772 : reciprocal 547720 549772 = 296941 :=
  recip_join (by decide) (by decide) v547720_548746 v548746_549772

private theorem v545669_549772 : reciprocal 545669 549772 = 573063 :=
  recip_join (by decide) (by decide) v545669_547720 v547720_549772

private theorem v541566_549772 : reciprocal 541566 549772 = 1137699 :=
  recip_join (by decide) (by decide) v541566_545669 v545669_549772

private theorem v549772_550797 : reciprocal 549772 550797 = 132612 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v550797_551823 : reciprocal 550797 551823 = 146883 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v549772_551823 : reciprocal 549772 551823 = 279495 :=
  recip_join (by decide) (by decide) v549772_550797 v550797_551823

private theorem v551823_552849 : reciprocal 551823 552849 = 133936 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v552849_553875 : reciprocal 552849 553875 = 144524 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v551823_553875 : reciprocal 551823 553875 = 278460 :=
  recip_join (by decide) (by decide) v551823_552849 v552849_553875

private theorem v549772_553875 : reciprocal 549772 553875 = 557955 :=
  recip_join (by decide) (by decide) v549772_551823 v551823_553875

private theorem v553875_554900 : reciprocal 553875 554900 = 144256 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v554900_555926 : reciprocal 554900 555926 = 113401 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v553875_555926 : reciprocal 553875 555926 = 257657 :=
  recip_join (by decide) (by decide) v553875_554900 v554900_555926

private theorem v555926_556952 : reciprocal 555926 556952 = 156294 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v556952_557978 : reciprocal 556952 557978 = 127330 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v555926_557978 : reciprocal 555926 557978 = 283624 :=
  recip_join (by decide) (by decide) v555926_556952 v556952_557978

private theorem v553875_557978 : reciprocal 553875 557978 = 541281 :=
  recip_join (by decide) (by decide) v553875_555926 v555926_557978

private theorem v549772_557978 : reciprocal 549772 557978 = 1099236 :=
  recip_join (by decide) (by decide) v549772_553875 v553875_557978

private theorem v541566_557978 : reciprocal 541566 557978 = 2236935 :=
  recip_join (by decide) (by decide) v541566_549772 v549772_557978

private theorem v525155_557978 : reciprocal 525155 557978 = 4558027 :=
  recip_join (by decide) (by decide) v525155_541566 v541566_557978

private theorem v557978_559067 : reciprocal 557978 559067 = 141410 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v559067_560157 : reciprocal 559067 560157 = 158996 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v557978_560157 : reciprocal 557978 560157 = 300406 :=
  recip_join (by decide) (by decide) v557978_559067 v559067_560157

private theorem v560157_561247 : reciprocal 560157 561247 = 158695 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v561247_562337 : reciprocal 561247 562337 = 117442 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v560157_562337 : reciprocal 560157 562337 = 276137 :=
  recip_join (by decide) (by decide) v560157_561247 v561247_562337

private theorem v557978_562337 : reciprocal 557978 562337 = 576543 :=
  recip_join (by decide) (by decide) v557978_560157 v560157_562337

private theorem v562337_563426 : reciprocal 562337 563426 = 163412 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v563426_564516 : reciprocal 563426 564516 = 141794 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v562337_564516 : reciprocal 562337 564516 = 305206 :=
  recip_join (by decide) (by decide) v562337_563426 v563426_564516

private theorem v564516_565606 : reciprocal 564516 565606 = 152135 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v565606_566696 : reciprocal 565606 566696 = 130665 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v564516_566696 : reciprocal 564516 566696 = 282800 :=
  recip_join (by decide) (by decide) v564516_565606 v565606_566696

private theorem v562337_566696 : reciprocal 562337 566696 = 588006 :=
  recip_join (by decide) (by decide) v562337_564516 v564516_566696

private theorem v557978_566696 : reciprocal 557978 566696 = 1164549 :=
  recip_join (by decide) (by decide) v557978_562337 v562337_566696

private theorem v566696_567785 : reciprocal 566696 567785 = 132184 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v567785_568875 : reciprocal 567785 568875 = 138975 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v566696_568875 : reciprocal 566696 568875 = 271159 :=
  recip_join (by decide) (by decide) v566696_567785 v567785_568875

private theorem v568875_569965 : reciprocal 568875 569965 = 158007 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v569965_571055 : reciprocal 569965 571055 = 159462 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v568875_571055 : reciprocal 568875 571055 = 317469 :=
  recip_join (by decide) (by decide) v568875_569965 v569965_571055

private theorem v566696_571055 : reciprocal 566696 571055 = 588628 :=
  recip_join (by decide) (by decide) v566696_568875 v568875_571055

private theorem v571055_572145 : reciprocal 571055 572145 = 138164 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v572145_573235 : reciprocal 572145 573235 = 148386 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v571055_573235 : reciprocal 571055 573235 = 286550 :=
  recip_join (by decide) (by decide) v571055_572145 v572145_573235

private theorem v573235_574325 : reciprocal 573235 574325 = 146357 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v574325_575415 : reciprocal 574325 575415 = 132167 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v573235_575415 : reciprocal 573235 575415 = 278524 :=
  recip_join (by decide) (by decide) v573235_574325 v574325_575415

private theorem v571055_575415 : reciprocal 571055 575415 = 565074 :=
  recip_join (by decide) (by decide) v571055_573235 v573235_575415

private theorem v566696_575415 : reciprocal 566696 575415 = 1153702 :=
  recip_join (by decide) (by decide) v566696_571055 v571055_575415

private theorem v557978_575415 : reciprocal 557978 575415 = 2318251 :=
  recip_join (by decide) (by decide) v557978_566696 v566696_575415

private theorem v575415_576504 : reciprocal 575415 576504 = 149276 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v576504_577594 : reciprocal 576504 577594 = 150727 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v575415_577594 : reciprocal 575415 577594 = 300003 :=
  recip_join (by decide) (by decide) v575415_576504 v576504_577594

private theorem v577594_578684 : reciprocal 577594 578684 = 138331 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v578684_579774 : reciprocal 578684 579774 = 148425 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v577594_579774 : reciprocal 577594 579774 = 286756 :=
  recip_join (by decide) (by decide) v577594_578684 v578684_579774

private theorem v575415_579774 : reciprocal 575415 579774 = 586759 :=
  recip_join (by decide) (by decide) v575415_577594 v577594_579774

private theorem v579774_580863 : reciprocal 579774 580863 = 134366 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v580863_581953 : reciprocal 580863 581953 = 149594 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v579774_581953 : reciprocal 579774 581953 = 283960 :=
  recip_join (by decide) (by decide) v579774_580863 v580863_581953

private theorem v581953_583043 : reciprocal 581953 583043 = 139011 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v583043_584133 : reciprocal 583043 584133 = 138760 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v581953_584133 : reciprocal 581953 584133 = 277771 :=
  recip_join (by decide) (by decide) v581953_583043 v583043_584133

private theorem v579774_584133 : reciprocal 579774 584133 = 561731 :=
  recip_join (by decide) (by decide) v579774_581953 v581953_584133

private theorem v575415_584133 : reciprocal 575415 584133 = 1148490 :=
  recip_join (by decide) (by decide) v575415_579774 v579774_584133

private theorem v584133_585222 : reciprocal 584133 585222 = 141912 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v585222_586312 : reciprocal 585222 586312 = 143357 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v584133_586312 : reciprocal 584133 586312 = 285269 :=
  recip_join (by decide) (by decide) v584133_585222 v585222_586312

private theorem v586312_587402 : reciprocal 586312 587402 = 151614 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v587402_588492 : reciprocal 587402 588492 = 154741 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v586312_588492 : reciprocal 586312 588492 = 306355 :=
  recip_join (by decide) (by decide) v586312_587402 v587402_588492

private theorem v584133_588492 : reciprocal 584133 588492 = 591624 :=
  recip_join (by decide) (by decide) v584133_586312 v586312_588492

private theorem v588492_589582 : reciprocal 588492 589582 = 128992 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v589582_590672 : reciprocal 589582 590672 = 133831 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v588492_590672 : reciprocal 588492 590672 = 262823 :=
  recip_join (by decide) (by decide) v588492_589582 v589582_590672

private theorem v590672_591762 : reciprocal 590672 591762 = 126811 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v591762_592852 : reciprocal 591762 592852 = 135021 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v590672_592852 : reciprocal 590672 592852 = 261832 :=
  recip_join (by decide) (by decide) v590672_591762 v591762_592852

private theorem v588492_592852 : reciprocal 588492 592852 = 524655 :=
  recip_join (by decide) (by decide) v588492_590672 v590672_592852

private theorem v584133_592852 : reciprocal 584133 592852 = 1116279 :=
  recip_join (by decide) (by decide) v584133_588492 v588492_592852

private theorem v575415_592852 : reciprocal 575415 592852 = 2264769 :=
  recip_join (by decide) (by decide) v575415_584133 v584133_592852

private theorem v557978_592852 : reciprocal 557978 592852 = 4583020 :=
  recip_join (by decide) (by decide) v557978_575415 v575415_592852

private theorem v592852_594009 : reciprocal 592852 594009 = 151623 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v594009_595167 : reciprocal 594009 595167 = 161401 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v592852_595167 : reciprocal 592852 595167 = 313024 :=
  recip_join (by decide) (by decide) v592852_594009 v594009_595167

private theorem v595167_596325 : reciprocal 595167 596325 = 145989 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v596325_597483 : reciprocal 596325 597483 = 140678 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v595167_597483 : reciprocal 595167 597483 = 286667 :=
  recip_join (by decide) (by decide) v595167_596325 v596325_597483

private theorem v592852_597483 : reciprocal 592852 597483 = 599691 :=
  recip_join (by decide) (by decide) v592852_595167 v595167_597483

private theorem v597483_598641 : reciprocal 597483 598641 = 133736 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v598641_599799 : reciprocal 598641 599799 = 150158 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v597483_599799 : reciprocal 597483 599799 = 283894 :=
  recip_join (by decide) (by decide) v597483_598641 v598641_599799

private theorem v599799_600957 : reciprocal 599799 600957 = 143199 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v600957_602115 : reciprocal 600957 602115 = 147909 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v599799_602115 : reciprocal 599799 602115 = 291108 :=
  recip_join (by decide) (by decide) v599799_600957 v600957_602115

private theorem v597483_602115 : reciprocal 597483 602115 = 575002 :=
  recip_join (by decide) (by decide) v597483_599799 v599799_602115

private theorem v592852_602115 : reciprocal 592852 602115 = 1174693 :=
  recip_join (by decide) (by decide) v592852_597483 v597483_602115

private theorem v602115_603273 : reciprocal 602115 603273 = 149291 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v603273_604431 : reciprocal 603273 604431 = 144023 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v602115_604431 : reciprocal 602115 604431 = 293314 :=
  recip_join (by decide) (by decide) v602115_603273 v603273_604431

private theorem v604431_605589 : reciprocal 604431 605589 = 143757 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v605589_606747 : reciprocal 605589 606747 = 140188 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v604431_606747 : reciprocal 604431 606747 = 283945 :=
  recip_join (by decide) (by decide) v604431_605589 v605589_606747

private theorem v602115_606747 : reciprocal 602115 606747 = 577259 :=
  recip_join (by decide) (by decide) v602115_604431 v604431_606747

private theorem v606747_607905 : reciprocal 606747 607905 = 141573 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v607905_609063 : reciprocal 607905 609063 = 147863 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v606747_609063 : reciprocal 606747 609063 = 289436 :=
  recip_join (by decide) (by decide) v606747_607905 v607905_609063

private theorem v609063_610221 : reciprocal 609063 610221 = 145953 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v610221_611379 : reciprocal 610221 611379 = 139122 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v609063_611379 : reciprocal 609063 611379 = 285075 :=
  recip_join (by decide) (by decide) v609063_610221 v610221_611379

private theorem v606747_611379 : reciprocal 606747 611379 = 574511 :=
  recip_join (by decide) (by decide) v606747_609063 v609063_611379

private theorem v602115_611379 : reciprocal 602115 611379 = 1151770 :=
  recip_join (by decide) (by decide) v602115_606747 v606747_611379

private theorem v592852_611379 : reciprocal 592852 611379 = 2326463 :=
  recip_join (by decide) (by decide) v592852_602115 v602115_611379

private theorem v611379_612536 : reciprocal 611379 612536 = 147026 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v612536_613694 : reciprocal 612536 613694 = 148369 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v611379_613694 : reciprocal 611379 613694 = 295395 :=
  recip_join (by decide) (by decide) v611379_612536 v612536_613694

private theorem v613694_614852 : reciprocal 613694 614852 = 136698 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v614852_616010 : reciprocal 614852 616010 = 138065 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v613694_616010 : reciprocal 613694 616010 = 274763 :=
  recip_join (by decide) (by decide) v613694_614852 v614852_616010

private theorem v611379_616010 : reciprocal 611379 616010 = 570158 :=
  recip_join (by decide) (by decide) v611379_613694 v613694_616010

private theorem v616010_617168 : reciprocal 616010 617168 = 160513 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v617168_618326 : reciprocal 617168 618326 = 140794 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v616010_618326 : reciprocal 616010 618326 = 301307 :=
  recip_join (by decide) (by decide) v616010_617168 v617168_618326

private theorem v618326_619484 : reciprocal 618326 619484 = 129223 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v619484_620642 : reciprocal 619484 620642 = 141870 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v618326_620642 : reciprocal 618326 620642 = 271093 :=
  recip_join (by decide) (by decide) v618326_619484 v619484_620642

private theorem v616010_620642 : reciprocal 616010 620642 = 572400 :=
  recip_join (by decide) (by decide) v616010_618326 v618326_620642

private theorem v611379_620642 : reciprocal 611379 620642 = 1142558 :=
  recip_join (by decide) (by decide) v611379_616010 v616010_620642

private theorem v620642_621800 : reciprocal 620642 621800 = 138398 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v621800_622958 : reciprocal 621800 622958 = 133322 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v620642_622958 : reciprocal 620642 622958 = 271720 :=
  recip_join (by decide) (by decide) v620642_621800 v621800_622958

private theorem v622958_624116 : reciprocal 622958 624116 = 137878 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v624116_625274 : reciprocal 624116 625274 = 144031 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v622958_625274 : reciprocal 622958 625274 = 281909 :=
  recip_join (by decide) (by decide) v622958_624116 v624116_625274

private theorem v620642_625274 : reciprocal 620642 625274 = 553629 :=
  recip_join (by decide) (by decide) v620642_622958 v622958_625274

private theorem v625274_626432 : reciprocal 625274 626432 = 121396 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v626432_627590 : reciprocal 626432 627590 = 132335 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v625274_627590 : reciprocal 625274 627590 = 253731 :=
  recip_join (by decide) (by decide) v625274_626432 v626432_627590

private theorem v627590_628748 : reciprocal 627590 628748 = 127322 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v628748_629906 : reciprocal 628748 629906 = 139781 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v627590_629906 : reciprocal 627590 629906 = 267103 :=
  recip_join (by decide) (by decide) v627590_628748 v628748_629906

private theorem v625274_629906 : reciprocal 625274 629906 = 520834 :=
  recip_join (by decide) (by decide) v625274_627590 v627590_629906

private theorem v620642_629906 : reciprocal 620642 629906 = 1074463 :=
  recip_join (by decide) (by decide) v620642_625274 v625274_629906

private theorem v611379_629906 : reciprocal 611379 629906 = 2217021 :=
  recip_join (by decide) (by decide) v611379_620642 v620642_629906

private theorem v592852_629906 : reciprocal 592852 629906 = 4543484 :=
  recip_join (by decide) (by decide) v592852_611379 v611379_629906

private theorem v629906_631136 : reciprocal 629906 631136 = 128429 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v631136_632366 : reciprocal 631136 632366 = 169315 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v629906_632366 : reciprocal 629906 632366 = 297744 :=
  recip_join (by decide) (by decide) v629906_631136 v631136_632366

private theorem v632366_633596 : reciprocal 632366 633596 = 135822 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v633596_634827 : reciprocal 633596 634827 = 152889 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v632366_634827 : reciprocal 632366 634827 = 288711 :=
  recip_join (by decide) (by decide) v632366_633596 v633596_634827

private theorem v629906_634827 : reciprocal 629906 634827 = 586455 :=
  recip_join (by decide) (by decide) v629906_632366 v632366_634827

private theorem v634827_636057 : reciprocal 634827 636057 = 149452 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v636057_637287 : reciprocal 636057 637287 = 138177 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v634827_637287 : reciprocal 634827 637287 = 287629 :=
  recip_join (by decide) (by decide) v634827_636057 v636057_637287

private theorem v637287_638517 : reciprocal 637287 638517 = 137925 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v638517_639748 : reciprocal 638517 639748 = 132936 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v637287_639748 : reciprocal 637287 639748 = 270861 :=
  recip_join (by decide) (by decide) v637287_638517 v638517_639748

private theorem v634827_639748 : reciprocal 634827 639748 = 558490 :=
  recip_join (by decide) (by decide) v634827_637287 v637287_639748

private theorem v629906_639748 : reciprocal 629906 639748 = 1144945 :=
  recip_join (by decide) (by decide) v629906_634827 v634827_639748

private theorem v639748_640978 : reciprocal 639748 640978 = 140493 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v640978_642208 : reciprocal 640978 642208 = 135548 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v639748_642208 : reciprocal 639748 642208 = 276041 :=
  recip_join (by decide) (by decide) v639748_640978 v640978_642208

private theorem v642208_643438 : reciprocal 642208 643438 = 125971 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v643438_644669 : reciprocal 643438 644669 = 153660 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v642208_644669 : reciprocal 642208 644669 = 279631 :=
  recip_join (by decide) (by decide) v642208_643438 v643438_644669

private theorem v639748_644669 : reciprocal 639748 644669 = 555672 :=
  recip_join (by decide) (by decide) v639748_642208 v642208_644669

private theorem v644669_645899 : reciprocal 644669 645899 = 151826 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v645899_647130 : reciprocal 645899 647130 = 140701 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v644669_647130 : reciprocal 644669 647130 = 292527 :=
  recip_join (by decide) (by decide) v644669_645899 v645899_647130

private theorem v647130_648360 : reciprocal 647130 648360 = 154327 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v648360_649591 : reciprocal 648360 649591 = 135542 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v647130_649591 : reciprocal 647130 649591 = 289869 :=
  recip_join (by decide) (by decide) v647130_648360 v648360_649591

private theorem v644669_649591 : reciprocal 644669 649591 = 582396 :=
  recip_join (by decide) (by decide) v644669_647130 v647130_649591

private theorem v639748_649591 : reciprocal 639748 649591 = 1138068 :=
  recip_join (by decide) (by decide) v639748_644669 v644669_649591

private theorem v629906_649591 : reciprocal 629906 649591 = 2283013 :=
  recip_join (by decide) (by decide) v629906_639748 v639748_649591

private theorem v649591_650821 : reciprocal 649591 650821 = 127626 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v650821_652051 : reciprocal 650821 652051 = 141189 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v649591_652051 : reciprocal 649591 652051 = 268815 :=
  recip_join (by decide) (by decide) v649591_650821 v650821_652051

private theorem v652051_653281 : reciprocal 652051 653281 = 148577 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v653281_654512 : reciprocal 653281 654512 = 142178 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v652051_654512 : reciprocal 652051 654512 = 290755 :=
  recip_join (by decide) (by decide) v652051_653281 v653281_654512

private theorem v649591_654512 : reciprocal 649591 654512 = 559570 :=
  recip_join (by decide) (by decide) v649591_652051 v652051_654512

private theorem v654512_655742 : reciprocal 654512 655742 = 151072 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v655742_656972 : reciprocal 655742 656972 = 123358 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v654512_656972 : reciprocal 654512 656972 = 274430 :=
  recip_join (by decide) (by decide) v654512_655742 v655742_656972

private theorem v656972_658202 : reciprocal 656972 658202 = 135298 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v658202_659433 : reciprocal 658202 659433 = 136572 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v656972_659433 : reciprocal 656972 659433 = 271870 :=
  recip_join (by decide) (by decide) v656972_658202 v658202_659433

private theorem v654512_659433 : reciprocal 654512 659433 = 546300 :=
  recip_join (by decide) (by decide) v654512_656972 v656972_659433

private theorem v649591_659433 : reciprocal 649591 659433 = 1105870 :=
  recip_join (by decide) (by decide) v649591_654512 v654512_659433

private theorem v659433_660663 : reciprocal 659433 660663 = 155994 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v660663_661893 : reciprocal 660663 661893 = 131527 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v659433_661893 : reciprocal 659433 661893 = 287521 :=
  recip_join (by decide) (by decide) v659433_660663 v660663_661893

private theorem v661893_663123 : reciprocal 661893 663123 = 137314 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v663123_664354 : reciprocal 663123 664354 = 141573 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v661893_664354 : reciprocal 661893 664354 = 278887 :=
  recip_join (by decide) (by decide) v661893_663123 v663123_664354

private theorem v659433_664354 : reciprocal 659433 664354 = 566408 :=
  recip_join (by decide) (by decide) v659433_661893 v661893_664354

private theorem v664354_665584 : reciprocal 664354 665584 = 151840 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v665584_666815 : reciprocal 665584 666815 = 132047 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v664354_666815 : reciprocal 664354 666815 = 283887 :=
  recip_join (by decide) (by decide) v664354_665584 v665584_666815

private theorem v666815_668045 : reciprocal 666815 668045 = 134800 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v668045_669276 : reciprocal 668045 669276 = 119595 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v666815_669276 : reciprocal 666815 669276 = 254395 :=
  recip_join (by decide) (by decide) v666815_668045 v668045_669276

private theorem v664354_669276 : reciprocal 664354 669276 = 538282 :=
  recip_join (by decide) (by decide) v664354_666815 v666815_669276

private theorem v659433_669276 : reciprocal 659433 669276 = 1104690 :=
  recip_join (by decide) (by decide) v659433_664354 v664354_669276

private theorem v649591_669276 : reciprocal 649591 669276 = 2210560 :=
  recip_join (by decide) (by decide) v649591_659433 v659433_669276

private theorem v629906_669276 : reciprocal 629906 669276 = 4493573 :=
  recip_join (by decide) (by decide) v629906_649591 v649591_669276

private theorem v669276_670583 : reciprocal 669276 670583 = 152204 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v670583_671890 : reciprocal 670583 671890 = 138508 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v669276_671890 : reciprocal 669276 671890 = 290712 :=
  recip_join (by decide) (by decide) v669276_670583 v670583_671890

private theorem v671890_673197 : reciprocal 671890 673197 = 153108 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v673197_674504 : reciprocal 673197 674504 = 143912 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v671890_674504 : reciprocal 671890 674504 = 297020 :=
  recip_join (by decide) (by decide) v671890_673197 v673197_674504

private theorem v669276_674504 : reciprocal 669276 674504 = 587732 :=
  recip_join (by decide) (by decide) v669276_671890 v671890_674504

private theorem v674504_675811 : reciprocal 674504 675811 = 143630 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v675811_677118 : reciprocal 675811 677118 = 149259 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v674504_677118 : reciprocal 674504 677118 = 292889 :=
  recip_join (by decide) (by decide) v674504_675811 v675811_677118

private theorem v677118_678425 : reciprocal 677118 678425 = 125366 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v678425_679733 : reciprocal 678425 679733 = 153101 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v677118_679733 : reciprocal 677118 679733 = 278467 :=
  recip_join (by decide) (by decide) v677118_678425 v678425_679733

private theorem v674504_679733 : reciprocal 674504 679733 = 571356 :=
  recip_join (by decide) (by decide) v674504_677118 v677118_679733

private theorem v669276_679733 : reciprocal 669276 679733 = 1159088 :=
  recip_join (by decide) (by decide) v669276_674504 v674504_679733

private theorem v679733_681040 : reciprocal 679733 681040 = 157218 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v681040_682347 : reciprocal 681040 682347 = 149574 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v679733_682347 : reciprocal 679733 682347 = 306792 :=
  recip_join (by decide) (by decide) v679733_681040 v681040_682347

private theorem v682347_683654 : reciprocal 682347 683654 = 122945 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v683654_684962 : reciprocal 683654 684962 = 149017 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v682347_684962 : reciprocal 682347 684962 = 271962 :=
  recip_join (by decide) (by decide) v682347_683654 v683654_684962

private theorem v679733_684962 : reciprocal 679733 684962 = 578754 :=
  recip_join (by decide) (by decide) v679733_682347 v682347_684962

private theorem v684962_686269 : reciprocal 684962 686269 = 145805 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v686269_687576 : reciprocal 686269 687576 = 149878 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v684962_687576 : reciprocal 684962 687576 = 295683 :=
  recip_join (by decide) (by decide) v684962_686269 v686269_687576

private theorem v687576_688883 : reciprocal 687576 688883 = 139439 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v688883_690191 : reciprocal 688883 690191 = 142077 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v687576_690191 : reciprocal 687576 690191 = 281516 :=
  recip_join (by decide) (by decide) v687576_688883 v688883_690191

private theorem v684962_690191 : reciprocal 684962 690191 = 577199 :=
  recip_join (by decide) (by decide) v684962_687576 v687576_690191

private theorem v679733_690191 : reciprocal 679733 690191 = 1155953 :=
  recip_join (by decide) (by decide) v679733_684962 v684962_690191

private theorem v669276_690191 : reciprocal 669276 690191 = 2315041 :=
  recip_join (by decide) (by decide) v669276_679733 v679733_690191

private theorem v690191_691498 : reciprocal 690191 691498 = 121546 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v691498_692805 : reciprocal 691498 692805 = 157422 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v690191_692805 : reciprocal 690191 692805 = 278968 :=
  recip_join (by decide) (by decide) v690191_691498 v691498_692805

private theorem v692805_694112 : reciprocal 692805 694112 = 135498 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v694112_695419 : reciprocal 694112 695419 = 146762 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v692805_695419 : reciprocal 692805 695419 = 282260 :=
  recip_join (by decide) (by decide) v692805_694112 v694112_695419

private theorem v690191_695419 : reciprocal 690191 695419 = 561228 :=
  recip_join (by decide) (by decide) v690191_692805 v692805_695419

private theorem v695419_696726 : reciprocal 695419 696726 = 134995 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v696726_698033 : reciprocal 696726 698033 = 146211 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v695419_698033 : reciprocal 695419 698033 = 281206 :=
  recip_join (by decide) (by decide) v695419_696726 v696726_698033

private theorem v698033_699340 : reciprocal 698033 699340 = 125906 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v699340_700648 : reciprocal 699340 700648 = 135664 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v698033_700648 : reciprocal 698033 700648 = 261570 :=
  recip_join (by decide) (by decide) v698033_699340 v699340_700648

private theorem v695419_700648 : reciprocal 695419 700648 = 542776 :=
  recip_join (by decide) (by decide) v695419_698033 v698033_700648

private theorem v690191_700648 : reciprocal 690191 700648 = 1104004 :=
  recip_join (by decide) (by decide) v690191_695419 v695419_700648

private theorem v700648_701955 : reciprocal 700648 701955 = 131137 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v701955_703262 : reciprocal 701955 703262 = 146551 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v700648_703262 : reciprocal 700648 703262 = 277688 :=
  recip_join (by decide) (by decide) v700648_701955 v701955_703262

private theorem v703262_704569 : reciprocal 703262 704569 = 142007 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v704569_705877 : reciprocal 704569 705877 = 140342 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v703262_705877 : reciprocal 703262 705877 = 282349 :=
  recip_join (by decide) (by decide) v703262_704569 v704569_705877

private theorem v700648_705877 : reciprocal 700648 705877 = 560037 :=
  recip_join (by decide) (by decide) v700648_703262 v703262_705877

private theorem v705877_707184 : reciprocal 705877 707184 = 145737 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v707184_708491 : reciprocal 707184 708491 = 145450 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v705877_708491 : reciprocal 705877 708491 = 291187 :=
  recip_join (by decide) (by decide) v705877_707184 v707184_708491

private theorem v708491_709798 : reciprocal 708491 709798 = 129686 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v709798_711106 : reciprocal 709798 711106 = 149142 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v708491_711106 : reciprocal 708491 711106 = 278828 :=
  recip_join (by decide) (by decide) v708491_709798 v709798_711106

private theorem v705877_711106 : reciprocal 705877 711106 = 570015 :=
  recip_join (by decide) (by decide) v705877_708491 v708491_711106

private theorem v700648_711106 : reciprocal 700648 711106 = 1130052 :=
  recip_join (by decide) (by decide) v700648_705877 v705877_711106

private theorem v690191_711106 : reciprocal 690191 711106 = 2234056 :=
  recip_join (by decide) (by decide) v690191_700648 v700648_711106

private theorem v669276_711106 : reciprocal 669276 711106 = 4549097 :=
  recip_join (by decide) (by decide) v669276_690191 v690191_711106

private theorem v711106_712494 : reciprocal 711106 712494 = 143245 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v712494_713883 : reciprocal 712494 713883 = 142972 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v711106_713883 : reciprocal 711106 713883 = 286217 :=
  recip_join (by decide) (by decide) v711106_712494 v712494_713883

private theorem v713883_715272 : reciprocal 713883 715272 = 135688 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v715272_716661 : reciprocal 715272 716661 = 143807 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v713883_716661 : reciprocal 713883 716661 = 279495 :=
  recip_join (by decide) (by decide) v713883_715272 v715272_716661

private theorem v711106_716661 : reciprocal 711106 716661 = 565712 :=
  recip_join (by decide) (by decide) v711106_713883 v713883_716661

private theorem v716661_718050 : reciprocal 716661 718050 = 132390 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v718050_719439 : reciprocal 718050 719439 = 133521 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v716661_719439 : reciprocal 716661 719439 = 265911 :=
  recip_join (by decide) (by decide) v716661_718050 v718050_719439

private theorem v719439_720828 : reciprocal 719439 720828 = 142977 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v720828_722217 : reciprocal 720828 722217 = 153795 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v719439_722217 : reciprocal 719439 722217 = 296772 :=
  recip_join (by decide) (by decide) v719439_720828 v720828_722217

private theorem v716661_722217 : reciprocal 716661 722217 = 562683 :=
  recip_join (by decide) (by decide) v716661_719439 v719439_722217

private theorem v711106_722217 : reciprocal 711106 722217 = 1128395 :=
  recip_join (by decide) (by decide) v711106_716661 v716661_722217

private theorem v722217_723605 : reciprocal 722217 723605 = 154872 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v723605_724994 : reciprocal 723605 724994 = 144910 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v722217_724994 : reciprocal 722217 724994 = 299782 :=
  recip_join (by decide) (by decide) v722217_723605 v723605_724994

private theorem v724994_726383 : reciprocal 724994 726383 = 134996 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v726383_727772 : reciprocal 726383 727772 = 145742 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v724994_727772 : reciprocal 724994 727772 = 280738 :=
  recip_join (by decide) (by decide) v724994_726383 v726383_727772

private theorem v722217_727772 : reciprocal 722217 727772 = 580520 :=
  recip_join (by decide) (by decide) v722217_724994 v724994_727772

private theorem v727772_729161 : reciprocal 727772 729161 = 137215 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v729161_730550 : reciprocal 729161 730550 = 131499 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v727772_730550 : reciprocal 727772 730550 = 268714 :=
  recip_join (by decide) (by decide) v727772_729161 v729161_730550

private theorem v730550_731939 : reciprocal 730550 731939 = 154473 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v731939_733328 : reciprocal 731939 733328 = 133708 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v730550_733328 : reciprocal 730550 733328 = 288181 :=
  recip_join (by decide) (by decide) v730550_731939 v731939_733328

private theorem v727772_733328 : reciprocal 727772 733328 = 556895 :=
  recip_join (by decide) (by decide) v727772_730550 v730550_733328

private theorem v722217_733328 : reciprocal 722217 733328 = 1137415 :=
  recip_join (by decide) (by decide) v722217_727772 v727772_733328

private theorem v711106_733328 : reciprocal 711106 733328 = 2265810 :=
  recip_join (by decide) (by decide) v711106_722217 v722217_733328

private theorem v733328_734716 : reciprocal 733328 734716 = 138913 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v734716_736105 : reciprocal 734716 736105 = 153597 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v733328_736105 : reciprocal 733328 736105 = 292510 :=
  recip_join (by decide) (by decide) v733328_734716 v734716_736105

private theorem v736105_737494 : reciprocal 736105 737494 = 127530 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v737494_738883 : reciprocal 737494 738883 = 139483 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v736105_738883 : reciprocal 736105 738883 = 267013 :=
  recip_join (by decide) (by decide) v736105_737494 v737494_738883

private theorem v733328_738883 : reciprocal 733328 738883 = 559523 :=
  recip_join (by decide) (by decide) v733328_736105 v736105_738883

private theorem v738883_740272 : reciprocal 738883 740272 = 145990 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v740272_741661 : reciprocal 740272 741661 = 130866 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v738883_741661 : reciprocal 738883 741661 = 276856 :=
  recip_join (by decide) (by decide) v738883_740272 v740272_741661

private theorem v741661_743050 : reciprocal 741661 743050 = 136007 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v743050_744439 : reciprocal 743050 744439 = 124998 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v741661_744439 : reciprocal 741661 744439 = 261005 :=
  recip_join (by decide) (by decide) v741661_743050 v743050_744439

private theorem v738883_744439 : reciprocal 738883 744439 = 537861 :=
  recip_join (by decide) (by decide) v738883_741661 v741661_744439

private theorem v733328_744439 : reciprocal 733328 744439 = 1097384 :=
  recip_join (by decide) (by decide) v733328_738883 v738883_744439

private theorem v744439_745828 : reciprocal 744439 745828 = 122078 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v745828_747217 : reciprocal 745828 747217 = 132573 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v744439_747217 : reciprocal 744439 747217 = 254651 :=
  recip_join (by decide) (by decide) v744439_745828 v745828_747217

private theorem v747217_748606 : reciprocal 747217 748606 = 134996 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v748606_749995 : reciprocal 748606 749995 = 142748 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v747217_749995 : reciprocal 747217 749995 = 277744 :=
  recip_join (by decide) (by decide) v747217_748606 v748606_749995

private theorem v744439_749995 : reciprocal 744439 749995 = 532395 :=
  recip_join (by decide) (by decide) v744439_747217 v747217_749995

private theorem v749995_751384 : reciprocal 749995 751384 = 141145 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v751384_752773 : reciprocal 751384 752773 = 135573 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v749995_752773 : reciprocal 749995 752773 = 276718 :=
  recip_join (by decide) (by decide) v749995_751384 v751384_752773

private theorem v752773_754162 : reciprocal 752773 754162 = 140628 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v754162_755551 : reciprocal 754162 755551 = 140366 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v752773_755551 : reciprocal 752773 755551 = 280994 :=
  recip_join (by decide) (by decide) v752773_754162 v754162_755551

private theorem v749995_755551 : reciprocal 749995 755551 = 557712 :=
  recip_join (by decide) (by decide) v749995_752773 v752773_755551

private theorem v744439_755551 : reciprocal 744439 755551 = 1090107 :=
  recip_join (by decide) (by decide) v744439_749995 v749995_755551

private theorem v733328_755551 : reciprocal 733328 755551 = 2187491 :=
  recip_join (by decide) (by decide) v733328_744439 v744439_755551

private theorem v711106_755551 : reciprocal 711106 755551 = 4453301 :=
  recip_join (by decide) (by decide) v711106_733328 v733328_755551

private theorem v755551_757026 : reciprocal 755551 757026 = 128216 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v757026_758502 : reciprocal 757026 758502 = 139824 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v755551_758502 : reciprocal 755551 758502 = 268040 :=
  recip_join (by decide) (by decide) v755551_757026 v757026_758502

private theorem v758502_759977 : reciprocal 758502 759977 = 154041 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v759977_761453 : reciprocal 759977 761453 = 152423 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v758502_761453 : reciprocal 758502 761453 = 306464 :=
  recip_join (by decide) (by decide) v758502_759977 v759977_761453

private theorem v755551_761453 : reciprocal 755551 761453 = 574504 :=
  recip_join (by decide) (by decide) v755551_758502 v758502_761453

private theorem v761453_762928 : reciprocal 761453 762928 = 137708 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v762928_764404 : reciprocal 762928 764404 = 149220 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v761453_764404 : reciprocal 761453 764404 = 286928 :=
  recip_join (by decide) (by decide) v761453_762928 v762928_764404

private theorem v764404_765880 : reciprocal 764404 765880 = 145010 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v765880_767356 : reciprocal 765880 767356 = 147353 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v764404_767356 : reciprocal 764404 767356 = 292363 :=
  recip_join (by decide) (by decide) v764404_765880 v765880_767356

private theorem v761453_767356 : reciprocal 761453 767356 = 579291 :=
  recip_join (by decide) (by decide) v761453_764404 v764404_767356

private theorem v755551_767356 : reciprocal 755551 767356 = 1153795 :=
  recip_join (by decide) (by decide) v755551_761453 v761453_767356

private theorem v767356_768831 : reciprocal 767356 768831 = 143153 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v768831_770307 : reciprocal 768831 770307 = 144180 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v767356_770307 : reciprocal 767356 770307 = 287333 :=
  recip_join (by decide) (by decide) v767356_768831 v768831_770307

private theorem v770307_771783 : reciprocal 770307 771783 = 146491 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v771783_773259 : reciprocal 771783 773259 = 134570 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v770307_773259 : reciprocal 770307 773259 = 281061 :=
  recip_join (by decide) (by decide) v770307_771783 v771783_773259

private theorem v767356_773259 : reciprocal 767356 773259 = 568394 :=
  recip_join (by decide) (by decide) v767356_770307 v770307_773259

private theorem v773259_774734 : reciprocal 773259 774734 = 140773 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v774734_776210 : reciprocal 774734 776210 = 132772 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v773259_776210 : reciprocal 773259 776210 = 273545 :=
  recip_join (by decide) (by decide) v773259_774734 v774734_776210

private theorem v776210_777686 : reciprocal 776210 777686 = 140230 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v777686_779162 : reciprocal 777686 779162 = 145102 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v776210_779162 : reciprocal 776210 779162 = 285332 :=
  recip_join (by decide) (by decide) v776210_777686 v777686_779162

private theorem v773259_779162 : reciprocal 773259 779162 = 558877 :=
  recip_join (by decide) (by decide) v773259_776210 v776210_779162

private theorem v767356_779162 : reciprocal 767356 779162 = 1127271 :=
  recip_join (by decide) (by decide) v767356_773259 v773259_779162

private theorem v755551_779162 : reciprocal 755551 779162 = 2281066 :=
  recip_join (by decide) (by decide) v755551_767356 v767356_779162

private theorem v779162_780637 : reciprocal 779162 780637 = 126895 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v780637_782113 : reciprocal 780637 782113 = 154787 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v779162_782113 : reciprocal 779162 782113 = 281682 :=
  recip_join (by decide) (by decide) v779162_780637 v780637_782113

private theorem v782113_783588 : reciprocal 782113 783588 = 130245 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v783588_785064 : reciprocal 783588 785064 = 141471 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v782113_785064 : reciprocal 782113 785064 = 271716 :=
  recip_join (by decide) (by decide) v782113_783588 v783588_785064

private theorem v779162_785064 : reciprocal 779162 785064 = 553398 :=
  recip_join (by decide) (by decide) v779162_782113 v782113_785064

private theorem v785064_786539 : reciprocal 785064 786539 = 137394 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v786539_788015 : reciprocal 786539 788015 = 138400 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v785064_788015 : reciprocal 785064 788015 = 275794 :=
  recip_join (by decide) (by decide) v785064_786539 v786539_788015

private theorem v788015_789491 : reciprocal 788015 789491 = 139410 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v789491_790967 : reciprocal 789491 790967 = 140411 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v788015_790967 : reciprocal 788015 790967 = 279821 :=
  recip_join (by decide) (by decide) v788015_789491 v789491_790967

private theorem v785064_790967 : reciprocal 785064 790967 = 555615 :=
  recip_join (by decide) (by decide) v785064_788015 v788015_790967

private theorem v779162_790967 : reciprocal 779162 790967 = 1109013 :=
  recip_join (by decide) (by decide) v779162_785064 v785064_790967

private theorem v790967_792442 : reciprocal 790967 792442 = 140150 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v792442_793918 : reciprocal 792442 793918 = 137365 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v790967_793918 : reciprocal 790967 793918 = 277515 :=
  recip_join (by decide) (by decide) v790967_792442 v792442_793918

private theorem v793918_795394 : reciprocal 793918 795394 = 139638 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v795394_796870 : reciprocal 795394 796870 = 144390 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v793918_796870 : reciprocal 793918 796870 = 284028 :=
  recip_join (by decide) (by decide) v793918_795394 v795394_796870

private theorem v790967_796870 : reciprocal 790967 796870 = 561543 :=
  recip_join (by decide) (by decide) v790967_793918 v793918_796870

private theorem v796870_798345 : reciprocal 796870 798345 = 140355 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v798345_799821 : reciprocal 798345 799821 = 126340 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v796870_799821 : reciprocal 796870 799821 = 266695 :=
  recip_join (by decide) (by decide) v796870_798345 v798345_799821

private theorem v799821_801297 : reciprocal 799821 801297 = 146092 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v801297_802773 : reciprocal 801297 802773 = 124624 := by
  rw [← fastRecip_eq]
  decide +kernel

private theorem v799821_802773 : reciprocal 799821 802773 = 270716 :=
  recip_join (by decide) (by decide) v799821_801297 v801297_802773

private theorem v796870_802773 : reciprocal 796870 802773 = 537411 :=
  recip_join (by decide) (by decide) v796870_799821 v799821_802773

private theorem v790967_802773 : reciprocal 790967 802773 = 1098954 :=
  recip_join (by decide) (by decide) v790967_796870 v796870_802773

private theorem v779162_802773 : reciprocal 779162 802773 = 2207967 :=
  recip_join (by decide) (by decide) v779162_790967 v790967_802773

private theorem v755551_802773 : reciprocal 755551 802773 = 4489033 :=
  recip_join (by decide) (by decide) v755551_779162 v779162_802773

theorem segments_valid : ∀ t ∈ segments, t.Valid := by
  simp only [segments,List.forall_mem_cons]
  exact ⟨v130_139.symm, v139_148.symm, v148_158.symm, v158_168.symm, v168_179.symm, v179_191.symm, v191_203.symm, v203_216.symm, v216_230.symm, v230_245.symm, v245_261.symm, v261_278.symm, v278_296.symm, v296_315.symm, v315_335.symm, v335_356.symm, v356_379.symm, v379_403.symm, v403_429.symm, v429_456.symm, v456_485.symm, v485_516.symm, v516_549.symm, v549_584.symm, v584_621.symm, v621_660.symm, v660_702.symm, v702_746.symm, v746_793.symm, v793_843.symm, v843_896.symm, v896_952.symm, v952_1012.symm, v1012_1076.symm, v1076_1144.symm, v1144_1216.symm, v1216_1292.symm, v1292_1373.symm, v1373_1459.symm, v1459_1551.symm, v1551_1648.symm, v1648_1751.symm, v1751_1861.symm, v1861_1978.symm, v1978_2102.symm, v2102_2234.symm, v2234_2374.symm, v2374_2523.symm, v2523_2681.symm, v2681_2849.symm, v2849_3028.symm, v3028_3218.symm, v3218_3420.symm, v3420_3634.symm, v3634_3862.symm, v3862_4104.symm, v4104_4361.symm, v4361_4634.symm, v4634_4924.symm, v4924_5232.symm, v5232_5559.symm, v5559_5907.symm, v5907_6277.symm, v6277_6670.symm, v6670_7087.symm, v7087_7530.symm, v7530_8001.symm, v8001_8502.symm, v8502_9034.symm, v9034_9599.symm, v9599_10199.symm, v10199_10837.symm, v10837_11515.symm, v11515_12235.symm, v12235_13000.symm, v13000_13813.symm, v13813_14677.symm, v14677_15595.symm, v15595_16570.symm, v16570_17606.symm, v17606_18707.symm, v18707_19877.symm, v19877_21120.symm, v21120_22440.symm, v22440_23843.symm, v23843_25334.symm, v25334_26918.symm, v26918_28601.symm, v28601_30389.symm, v30389_32289.symm, v32289_34308.symm, v34308_36453.symm, v36453_38732.symm, v38732_41153.symm, v41153_43726.symm, v43726_46459.symm, v46459_49363.symm, v49363_52449.symm, v52449_55728.symm, v55728_59211.symm, v59211_62912.symm, v62912_66844.symm, v66844_71022.symm, v71022_75461.symm, v75461_80178.symm, v80178_85190.symm, v85190_90515.symm, v90515_96173.symm, v96173_102184.symm, v102184_108571.symm, v108571_115357.symm, v115357_122567.symm, v122567_130228.symm, v130228_138368.symm, v138368_147016.symm, v147016_156205.symm, v156205_165968.symm, v165968_176341.symm, v176341_187363.symm, v187363_199074.symm, v199074_211517.symm, v211517_224737.symm, v224737_238784.symm, v238784_253708.symm, v253708_269565.symm, v269565_286413.symm, v286413_304314.symm, v304314_323334.symm, v323334_343543.symm, v343543_365015.symm, v365015_387829.symm, v387829_412069.symm, v412069_437824.symm, v437824_465188.symm, v465188_494263.symm, v494263_525155.symm, v525155_557978.symm, v557978_592852.symm, v592852_629906.symm, v629906_669276.symm, v669276_711106.symm, v711106_755551.symm, v755551_802773.symm, List.forall_mem_nil _⟩

private def bs0 : List PricedBucket := [
  ⟨⟨130,138,188277/2500000,320479/10000000⟩,88,42246269976,14932857⟩, ⟨⟨139,147,152693/2000000,164677/5000000⟩,88,42246269976,7194244⟩, ⟨⟨148,157,193293/2500000,337783/10000000⟩,88,42246269976,19703351⟩, ⟨⟨158,167,97911/1250000,346679/10000000⟩,88,42246269976,12122992⟩,
  ⟨⟨168,178,792783/10000000,71027/2000000⟩,88,42246269976,5780346⟩, ⟨⟨179,190,200649/2500000,363981/10000000⟩,88,42246269976,11111453⟩, ⟨⟨191,202,162527/2000000,46643/1250000⟩,88,42246269976,20518216⟩, ⟨⟨203,215,822063/10000000,95463/2500000⟩,88,42246269976,4739336⟩,
  ⟨⟨216,229,831667/10000000,390827/10000000⟩,87,42203300971,13256402⟩, ⟨⟨230,244,841383/10000000,100003/2500000⟩,87,42203300971,12625322⟩, ⟨⟨245,260,425579/5000000,5117/125000⟩,87,42203300971,7875113⟩, ⟨⟨261,277,430473/5000000,418829/10000000⟩,87,42203300971,14819897⟩,
  ⟨⟨278,295,870709/10000000,214191/5000000⟩,87,42203300971,10505255⟩, ⟨⟨296,314,27513/312500,437987/10000000⟩,87,42203300971,9667650⟩, ⟨⟨315,334,445021/5000000,447617/10000000⟩,87,42203300971,6175722⟩, ⟨⟨335,355,449783/5000000,14289/312500⟩,87,42203300971,11547393⟩,
  ⟨⟨356,378,908973/10000000,466861/10000000⟩,87,42203300971,8191275⟩, ⟨⟨379,402,45933/500000,7451/156250⟩,87,42203300971,12832838⟩, ⟨⟨403,428,928159/10000000,486777/10000000⟩,87,42203300971,7206917⟩, ⟨⟨429,455,937833/10000000,496977/10000000⟩,86,42154840553,11392064⟩,
  ⟨⟨456,484,236819/2500000,126759/2500000⟩,86,42154840553,10746216⟩, ⟨⟨485,515,59801/625000,5173/100000⟩,86,42154840553,10046762⟩, ⟨⟨516,548,483201/5000000,527717/10000000⟩,86,42154840553,7508011⟩, ⟨⟨549,583,975993/10000000,538243/10000000⟩,86,42154840553,8813414⟩,
  ⟨⟨584,620,197111/2000000,274421/5000000⟩,86,42154840553,13238279⟩, ⟨⟨621,659,49753/500000,559479/10000000⟩,86,42154840553,9294495⟩, ⟨⟨660,701,251121/2500000,570127/10000000⟩,86,42154840553,8813686⟩, ⟨⟨702,745,1014029/10000000,581013/10000000⟩,86,42154840553,8240102⟩,
  ⟨⟨746,792,204687/2000000,295921/5000000⟩,86,42154840553,7831319⟩, ⟨⟨793,842,129111/1250000,301413/5000000⟩,86,42154840553,9764291⟩, ⟨⟨843,895,260587/2500000,613919/10000000⟩,85,42100193783,9197305⟩, ⟨⟨896,951,525891/5000000,312541/5000000⟩,85,42100193783,7550694⟩,
  ⟨⟨952,1011,530581/5000000,636281/10000000⟩,85,42100193783,8157313⟩, ⟨⟨1012,1075,535309/5000000,647671/10000000⟩,85,42100193783,10571855⟩, ⟨⟨1076,1143,540053/5000000,329601/5000000⟩,85,42100193783,8142839⟩, ⟨⟨1144,1215,272397/2500000,335413/5000000⟩,85,42100193783,7634388⟩,
  ⟨⟨1216,1291,1099031/10000000,85313/1250000⟩,85,42100193783,9563453⟩, ⟨⟨1292,1372,1108411/10000000,173551/2500000⟩,85,42100193783,6807230⟩, ⟨⟨1373,1458,1117819/10000000,706039/10000000⟩,85,42100193783,8441521⟩, ⟨⟨1459,1550,1127219/10000000,717963/10000000⟩,85,42100193783,8660967⟩,
  ⟨⟨1551,1647,28417/250000,365033/5000000⟩,85,42100193783,9399668⟩, ⟨⟨1648,1750,573033/5000000,185543/2500000⟩,85,42100193783,7642788⟩, ⟨⟨1751,1860,231089/2000000,754369/10000000⟩,84,42038566406,6124661⟩, ⟨⟨1861,1977,145609/1250000,766729/10000000⟩,84,42038566406,7876518⟩,
  ⟨⟨1978,2101,587153/5000000,389599/5000000⟩,84,42038566406,9330293⟩, ⟨⟨2102,2233,1183713/10000000,197933/2500000⟩,84,42038566406,6482880⟩, ⟨⟨2234,2373,74571/625000,201097/2500000⟩,84,42038566406,8699216⟩, ⟨⟨2374,2522,1202541/10000000,817119/10000000⟩,84,42038566406,7399808⟩,
  ⟨⟨2523,2680,1211959/10000000,51873/625000⟩,84,42038566406,7297359⟩, ⟨⟨2681,2848,1221357/10000000,84289/1000000⟩,84,42038566406,9079288⟩, ⟨⟨2849,3027,1230761/10000000,10699/125000⟩,84,42038566406,7150676⟩, ⟨⟨3028,3217,310047/2500000,434541/5000000⟩,84,42038566406,6716808⟩,
  ⟨⟨3218,3419,312401/2500000,882329/10000000⟩,84,42038566406,7530607⟩, ⟨⟨3420,3633,78689/625000,895681/10000000⟩,83,41969066295,7923847⟩, ⟨⟨3634,3861,634207/5000000,909091/10000000⟩,83,41969066295,7207710⟩, ⟨⟨3862,4103,1277829/10000000,922637/10000000⟩,83,41969066295,7535294⟩,
  ⟨⟨4104,4360,1287233/10000000,936267/10000000⟩,83,41969066295,7090181⟩, ⟨⟨4361,4633,129663/1000000,949987/10000000⟩,83,41969066295,6456456⟩, ⟨⟨4634,4923,52241/400000,240951/2500000⟩,83,41969066295,6932310⟩, ⟨⟨4924,5231,1315417/10000000,195543/2000000⟩,83,41969066295,7507207⟩,
  ⟨⟨5232,5558,331201/2500000,991719/10000000⟩,83,41969066295,7034912⟩, ⟨⟨5559,5906,166773/1250000,251453/2500000⟩,83,41969066295,7663692⟩, ⟨⟨5907,6276,671789/5000000,510013/5000000⟩,83,41969066295,6383141⟩, ⟨⟨6277,6669,676489/5000000,1034349/10000000⟩,83,41969066295,6659002⟩,
  ⟨⟨6670,7086,681187/5000000,209753/2000000⟩,83,41969066295,7276307⟩, ⟨⟨7087,7529,1371757/10000000,1063261/10000000⟩,82,41890677987,6151485⟩, ⟨⟨7530,8000,690569/5000000,1077853/10000000⟩,82,41890677987,6845749⟩, ⟨⟨8001,8501,55621/400000,218511/2000000⟩,82,41890677987,6431806⟩,
  ⟨⟨8502,9033,699961/5000000,1107371/10000000⟩,82,41890677987,7075653⟩, ⟨⟨9034,9598,1409313/10000000,561139/5000000⟩,82,41890677987,6660652⟩, ⟨⟨9599,10198,1418699/10000000,1137277/10000000⟩,82,41890677987,6875596⟩, ⟨⟨10199,10836,17851/125000,1152367/10000000⟩,82,41890677987,6093279⟩,
  ⟨⟨10837,11514,1437467/10000000,583783/5000000⟩,82,41890677987,6447698⟩, ⟨⟨11515,12234,1446857/10000000,1182869/10000000⟩,82,41890677987,6144689⟩, ⟨⟨12235,12999,18203/125000,1198261/10000000⟩,82,41890677987,6823885⟩, ⟨⟨13000,13812,183203/1250000,606877/5000000⟩,82,41890677987,6415597⟩,
  ⟨⟨13813,14676,147501/1000000,24587/200000⟩,81,41802246357,5964046⟩, ⟨⟨14677,15594,1484397/10000000,1245047/10000000⟩,81,41802246357,6612315⟩, ⟨⟨15595,16569,1493783/10000000,630421/5000000⟩,81,41802246357,6227285⟩, ⟨⟨16570,17605,751583/5000000,1276731/10000000⟩,81,41802246357,6198442⟩,
  ⟨⟨17606,18706,1512549/10000000,16159/125000⟩,81,41802246357,6117740⟩, ⟨⟨18707,19876,304387/2000000,654407/5000000⟩,81,41802246357,5851391⟩, ⟨⟨19877,21119,1531321/10000000,1325007/10000000⟩,81,41802246357,6104226⟩, ⟨⟨21120,22439,770353/5000000,670649/5000000⟩,81,41802246357,6250260⟩,
  ⟨⟨22440,23842,775043/5000000,1355911/10000000⟩,81,41802246357,6180610⟩, ⟨⟨23843,25333,1559469/10000000,682647/5000000⟩,81,41802246357,5741168⟩, ⟨⟨25334,26917,784427/5000000,1374679/10000000⟩,81,41802246357,6086417⟩, ⟨⟨26918,28600,1578237/10000000,692031/5000000⟩,80,41702428286,5762349⟩,
  ⟨⟨28601,30388,79381/500000,278689/2000000⟩,80,41702428286,5772811⟩, ⟨⟨30389,32288,798501/5000000,1402827/10000000⟩,80,41702428286,5716386⟩, ⟨⟨32289,34307,803193/5000000,1412211/10000000⟩,80,41702428286,6164221⟩, ⟨⟨34308,36452,161577/1000000,284319/2000000⟩,80,41702428286,5574191⟩,
  ⟨⟨36453,38731,1625153/10000000,715489/5000000⟩,80,41702428286,5833645⟩, ⟨⟨38732,41152,204317/1250000,1440361/10000000⟩,80,41702428286,5611517⟩, ⟨⟨41153,43725,410979/2500000,1449741/10000000⟩,80,41702428286,5874708⟩, ⟨⟨43726,46458,16533/100000,11673/80000⟩,80,41702428286,5480847⟩,
  ⟨⟨46459,49362,41567/250000,293701/2000000⟩,80,41702428286,5594820⟩, ⟨⟨49363,52448,1672061/10000000,738943/5000000⟩,80,41702428286,5622968⟩, ⟨⟨52449,55727,1681443/10000000,371817/2500000⟩,80,41702428286,5548835⟩, ⟨⟨55728,59210,845413/5000000,1496651/10000000⟩,79,41589699783,5762217⟩,
  ⟨⟨59211,62911,340041/2000000,150603/1000000⟩,79,41589699783,5292861⟩, ⟨⟨62912,66843,854793/5000000,1515411/10000000⟩,79,41589699783,5398212⟩, ⟨⟨66844,71021,859483/5000000,1524791/10000000⟩,79,41589699783,5428012⟩, ⟨⟨71022,75460,864173/5000000,1534171/10000000⟩,79,41589699783,5464445⟩,
  ⟨⟨75461,80177,1737727/10000000,12059/78125⟩,79,41589699783,5359944⟩, ⟨⟨80178,85189,436777/2500000,1552933/10000000⟩,79,41589699783,5350363⟩, ⟨⟨85190,90514,1756489/10000000,781157/5000000⟩,79,41589699783,5338338⟩, ⟨⟨90515,96172,176587/1000000,314339/2000000⟩,79,41589699783,5378199⟩,
  ⟨⟨96173,102183,1775251/10000000,395269/2500000⟩,79,41589699783,5251786⟩, ⟨⟨102184,108570,223079/1250000,1590457/10000000⟩,79,41589699783,5134336⟩, ⟨⟨108571,115356,448503/2500000,1599837/10000000⟩,78,41462407796,5164286⟩, ⟨⟨115357,122566,1803393/10000000,804609/5000000⟩,78,41462407796,5253404⟩,
  ⟨⟨122567,130227,1812773/10000000,809299/5000000⟩,78,41462407796,5142999⟩, ⟨⟨130228,138367,1822153/10000000,813989/5000000⟩,78,41462407796,5153245⟩, ⟨⟨138368,147015,915767/5000000,1637359/10000000⟩,78,41462407796,5055145⟩, ⟨⟨147016,156204,920457/5000000,1646739/10000000⟩,78,41462407796,5147221⟩,
  ⟨⟨156205,165967,925147/5000000,1656119/10000000⟩,78,41462407796,4967828⟩, ⟨⟨165968,176340,929837/5000000,1665499/10000000⟩,78,41462407796,4978297⟩, ⟨⟨176341,187362,934527/5000000,1674879/10000000⟩,78,41462407796,5092860⟩, ⟨⟨187363,199073,375687/2000000,84213/500000⟩,78,41462407796,4979105⟩,
  ⟨⟨199074,211516,377563/2000000,42341/250000⟩,78,41462407796,4986005⟩, ⟨⟨211517,224736,474299/2500000,1703021/10000000⟩,78,41462407796,4872505⟩, ⟨⟨224737,238783,119161/625000,1712401/10000000⟩,77,41319365745,4856905⟩, ⟨⟨238784,253707,478989/2500000,1721781/10000000⟩,77,41319365745,4915449⟩,
  ⟨⟨253708,269564,240667/1250000,1731161/10000000⟩,77,41319365745,4884028⟩, ⟨⟨269565,286412,483679/2500000,1740541/10000000⟩,77,41319365745,4792663⟩, ⟨⟨286413,304313,60753/312500,1749921/10000000⟩,77,41319365745,4750110⟩, ⟨⟨304314,323333,488369/2500000,1759301/10000000⟩,77,41319365745,4850596⟩,
  ⟨⟨323334,343542,245357/1250000,1768681/10000000⟩,77,41319365745,4779502⟩, ⟨⟨343543,365014,1972237/10000000,889031/5000000⟩,77,41319365745,4743722⟩, ⟨⟨365015,387828,1981617/10000000,893721/5000000⟩,77,41319365745,4662916⟩, ⟨⟨387829,412068,1990997/10000000,898411/5000000⟩,77,41319365745,4701910⟩,
  ⟨⟨412069,437823,2000377/10000000,903101/5000000⟩,77,41319365745,4713033⟩, ⟨⟨437824,465187,2009757/10000000,907791/5000000⟩,76,41161046712,4609396⟩, ⟨⟨465188,494262,2019137/10000000,912481/5000000⟩,76,41161046712,4642944⟩]

private def bs16 : List PricedBucket := [
  ⟨⟨130,138,750119/10000000,15897/500000⟩,89,42104385686,14932857⟩, ⟨⟨139,147,152087/2000000,65349/2000000⟩,88,42064939870,7194244⟩, ⟨⟨148,157,96263/1250000,335107/10000000⟩,88,42064939870,19703351⟩, ⟨⟨158,167,39009/500000,171967/5000000⟩,88,42064939870,12122992⟩,
  ⟨⟨168,178,789637/10000000,176161/5000000⟩,88,42064939870,5780346⟩, ⟨⟨179,190,799411/10000000,180549/5000000⟩,88,42064939870,11111453⟩, ⟨⟨191,202,80941/1000000,92547/2500000⟩,88,42064939870,20518216⟩, ⟨⟨203,215,2047/25000,378827/10000000⟩,88,42064939870,4739336⟩,
  ⟨⟨216,229,414183/5000000,38773/1000000⟩,88,42064939870,13256402⟩, ⟨⟨230,244,209511/2500000,396843/10000000⟩,88,42064939870,12625322⟩, ⟨⟨245,260,847781/10000000,203059/5000000⟩,88,42064939870,7875113⟩, ⟨⟨261,277,85753/1000000,51939/1250000⟩,88,42064939870,14819897⟩,
  ⟨⟨278,295,433627/5000000,424989/10000000⟩,87,42020462059,10505255⟩, ⟨⟨296,314,438461/5000000,434517/10000000⟩,87,42020462059,9667650⟩, ⟨⟨315,334,88651/1000000,444071/10000000⟩,87,42020462059,6175722⟩, ⟨⟨335,355,223999/2500000,3629/80000⟩,87,42020462059,11547393⟩,
  ⟨⟨356,378,452683/5000000,463163/10000000⟩,87,42020462059,8191275⟩, ⟨⟨379,402,457507/5000000,473087/10000000⟩,87,42020462059,12832838⟩, ⟨⟨403,428,231119/2500000,241461/5000000⟩,87,42020462059,7206917⟩, ⟨⟨429,455,934111/10000000,6163/125000⟩,87,42020462059,11392064⟩,
  ⟨⟨456,484,943517/10000000,503019/10000000⟩,87,42020462059,10746216⟩, ⟨⟨485,515,953019/10000000,256601/5000000⟩,87,42020462059,10046762⟩, ⟨⟨516,548,962567/10000000,523537/10000000⟩,87,42020462059,7508011⟩, ⟨⟨549,583,24303/250000,26699/500000⟩,86,41970326710,8813414⟩,
  ⟨⟨584,620,196329/2000000,108899/2000000⟩,86,41970326710,13238279⟩, ⟨⟨621,659,991111/10000000,555047/10000000⟩,86,41970326710,9294495⟩, ⟨⟨660,701,500249/5000000,565611/10000000⟩,86,41970326710,8813686⟩, ⟨⟨702,745,202001/2000000,576411/10000000⟩,86,41970326710,8240102⟩,
  ⟨⟨746,792,509687/5000000,117431/2000000⟩,86,41970326710,7831319⟩, ⟨⟨793,842,1028789/10000000,598051/10000000⟩,86,41970326710,9764291⟩, ⟨⟨843,895,259553/2500000,19033/312500⟩,86,41970326710,9197305⟩, ⟨⟨896,951,130951/1250000,62013/1000000⟩,86,41970326710,7550694⟩,
  ⟨⟨952,1011,1056951/10000000,631241/10000000⟩,86,41970326710,8157313⟩, ⟨⟨1012,1075,106637/1000000,321271/5000000⟩,86,41970326710,10571855⟩, ⟨⟨1076,1143,53791/500000,32699/500000⟩,85,41913819178,8142839⟩, ⟨⟨1144,1215,67829/625000,665513/10000000⟩,85,41913819178,7634388⟩,
  ⟨⟨1216,1291,109467/1000000,677099/10000000⟩,85,41913819178,9563453⟩, ⟨⟨1292,1372,276003/2500000,137741/2000000⟩,85,41913819178,6807230⟩, ⟨⟨1373,1458,1113383/10000000,350223/5000000⟩,85,41913819178,8441521⟩, ⟨⟨1459,1550,561373/5000000,178069/2500000⟩,85,41913819178,8660967⟩,
  ⟨⟨1551,1647,1132169/10000000,362141/5000000⟩,85,41913819178,9399668⟩, ⟨⟨1648,1750,570759/5000000,368147/5000000⟩,85,41913819178,7642788⟩, ⟨⟨1751,1860,57543/500000,374197/5000000⟩,85,41913819178,6124661⟩, ⟨⟨1861,1977,4641/40000,760657/10000000⟩,85,41913819178,7876518⟩,
  ⟨⟨1978,2101,584823/5000000,386513/5000000⟩,85,41913819178,9330293⟩, ⟨⟨2102,2233,147377/1250000,785461/10000000⟩,85,41913819178,6482880⟩, ⟨⟨2234,2373,594201/5000000,798017/10000000⟩,84,41850125139,8699216⟩, ⟨⟨2374,2522,1197769/10000000,810647/10000000⟩,84,41850125139,7399808⟩,
  ⟨⟨2523,2680,24143/200000,164679/2000000⟩,84,41850125139,7297359⟩, ⟨⟨2681,2848,121651/1000000,836213/10000000⟩,84,41850125139,9079288⟩, ⟨⟨2849,3027,1225877/10000000,42457/500000⟩,84,41850125139,7150676⟩, ⟨⟨3028,3217,1235267/10000000,431099/5000000⟩,84,41850125139,6716808⟩,
  ⟨⟨3218,3419,622323/5000000,875341/10000000⟩,84,41850125139,7530607⟩, ⟨⟨3420,3633,313507/2500000,888587/10000000⟩,84,41850125139,7923847⟩, ⟨⟨3634,3861,1263381/10000000,901891/10000000⟩,84,41850125139,7207710⟩, ⟨⟨3862,4103,1272759/10000000,91533/1000000⟩,84,41850125139,7535294⟩,
  ⟨⟨4104,4360,10257/80000,928851/10000000⟩,84,41850125139,7090181⟩, ⟨⟨4361,4633,258297/2000000,942463/10000000⟩,83,41778326391,6456456⟩, ⟨⟨4634,4923,650421/5000000,956169/10000000⟩,83,41778326391,6932310⟩, ⟨⟨4924,5231,1310197/10000000,969971/10000000⟩,83,41778326391,7507207⟩,
  ⟨⟨5232,5558,1319547/10000000,122983/1250000⟩,83,41778326391,7034912⟩, ⟨⟨5559,5906,1328889/10000000,199569/2000000⟩,83,41778326391,7663692⟩, ⟨⟨5907,6276,1338247/10000000,252987/2500000⟩,83,41778326391,6383141⟩, ⟨⟨6277,6669,1347609/10000000,256539/2500000⟩,83,41778326391,6659002⟩,
  ⟨⟨6670,7086,169621/1250000,1040459/10000000⟩,83,41778326391,7276307⟩, ⟨⟨7087,7529,1366313/10000000,527419/5000000⟩,83,41778326391,6151485⟩, ⟨⟨7530,8000,1375657/10000000,267329/2500000⟩,83,41778326391,6845749⟩, ⟨⟨8001,8501,1385007/10000000,1083901/10000000⟩,83,41778326391,6431806⟩,
  ⟨⟨8502,9033,1394367/10000000,5493/50000⟩,83,41778326391,7075653⟩, ⟨⟨9034,9598,35093/250000,278347/2500000⟩,82,41697380007,6660652⟩, ⟨⟨9599,10198,1413069/10000000,282067/2500000⟩,82,41697380007,6875596⟩, ⟨⟨10199,10836,1422413/10000000,1143239/10000000⟩,82,41697380007,6093279⟩,
  ⟨⟨10837,11514,1431763/10000000,579159/5000000⟩,82,41697380007,6447698⟩, ⟨⟨11515,12234,288223/2000000,1173499/10000000⟩,82,41697380007,6144689⟩, ⟨⟨12235,12999,725231/5000000,1188771/10000000⟩,82,41697380007,6823885⟩, ⟨⟨13000,13812,45619/312500,60207/500000⟩,82,41697380007,6415597⟩,
  ⟨⟨13813,14676,367289/2500000,1219611/10000000⟩,82,41697380007,5964046⟩, ⟨⟨14677,15594,739253/5000000,77199/625000⟩,82,41697380007,6612315⟩, ⟨⟨15595,16569,92991/625000,156357/1250000⟩,82,41697380007,6227285⟩, ⟨⟨16570,17605,1497201/10000000,633309/5000000⟩,82,41697380007,6198442⟩,
  ⟨⟨17606,18706,1506547/10000000,1282481/10000000⟩,81,41606095374,6117740⟩, ⟨⟨18707,19876,303179/2000000,649223/5000000⟩,81,41606095374,5851391⟩, ⟨⟨19877,21119,381311/2500000,1314511/10000000⟩,81,41606095374,6104226⟩, ⟨⟨21120,22439,11989/78125,1330673/10000000⟩,81,41606095374,6250260⟩,
  ⟨⟨22440,23842,771967/5000000,336731/2500000⟩,81,41606095374,6180610⟩, ⟨⟨23843,25333,2427/15625,271821/2000000⟩,81,41606095374,5741168⟩, ⟨⟨25334,26917,390657/2500000,1368453/10000000⟩,81,41606095374,6086417⟩, ⟨⟨26918,28600,785987/5000000,1377799/10000000⟩,81,41606095374,5762349⟩,
  ⟨⟨28601,30388,39533/250000,277429/2000000⟩,81,41606095374,5772811⟩, ⟨⟨30389,32288,318133/2000000,139649/1000000⟩,81,41606095374,5716386⟩, ⟨⟨32289,34307,1600011/10000000,351459/2500000⟩,81,41606095374,6164221⟩, ⟨⟨34308,36452,804679/5000000,1415183/10000000⟩,80,41503103519,5574191⟩,
  ⟨⟨36453,38731,101169/625000,1424529/10000000⟩,80,41503103519,5833645⟩, ⟨⟨38732,41152,1628049/10000000,716937/5000000⟩,80,41503103519,5611517⟩, ⟨⟨41153,43725,1637393/10000000,721609/5000000⟩,80,41503103519,5874708⟩, ⟨⟨43726,46458,1646739/10000000,363141/2500000⟩,80,41503103519,5480847⟩,
  ⟨⟨46459,49362,828041/5000000,1461907/10000000⟩,80,41503103519,5594820⟩, ⟨⟨49363,52448,832713/5000000,1471251/10000000⟩,80,41503103519,5622968⟩, ⟨⟨52449,55727,1674771/10000000,370149/2500000⟩,80,41503103519,5548835⟩, ⟨⟨55728,59210,421029/2500000,1489941/10000000⟩,80,41503103519,5762217⟩,
  ⟨⟨59211,62911,1693459/10000000,374821/2500000⟩,80,41503103519,5292861⟩, ⟨⟨62912,66843,851401/5000000,1508627/10000000⟩,80,41503103519,5398212⟩, ⟨⟨66844,71021,342429/2000000,151797/1000000⟩,80,41503103519,5428012⟩, ⟨⟨71022,75460,107593/625000,1527313/10000000⟩,79,41386874666,5464445⟩,
  ⟨⟨75461,80177,1730831/10000000,96041/625000⟩,79,41386874666,5359944⟩, ⟨⟨80178,85189,69607/400000,773/5000⟩,79,41386874666,5350363⟩, ⟨⟨85190,90514,1749519/10000000,97209/625000⟩,79,41386874666,5338338⟩, ⟨⟨90515,96172,1758863/10000000,97793/625000⟩,79,41386874666,5378199⟩,
  ⟨⟨96173,102183,1768207/10000000,98377/625000⟩,79,41386874666,5251786⟩, ⟨⟨102184,108570,35551/200000,12667/80000⟩,79,41386874666,5134336⟩, ⟨⟨108571,115356,1786893/10000000,796359/5000000⟩,79,41386874666,5164286⟩, ⟨⟨115357,122566,449059/2500000,1602061/10000000⟩,79,41386874666,5253404⟩,
  ⟨⟨122567,130227,1805579/10000000,402851/2500000⟩,79,41386874666,5142999⟩, ⟨⟨130228,138367,1814923/10000000,405187/2500000⟩,79,41386874666,5153245⟩, ⟨⟨138368,147015,912133/5000000,1630091/10000000⟩,78,41255950521,5055145⟩, ⟨⟨147016,156204,1833609/10000000,819717/5000000⟩,78,41255950521,5147221⟩,
  ⟨⟨156205,165967,230369/1250000,1648777/10000000⟩,78,41255950521,4967828⟩, ⟨⟨165968,176340,370459/2000000,41453/250000⟩,78,41255950521,4978297⟩, ⟨⟨176341,187362,1861637/10000000,833731/5000000⟩,78,41255950521,5092860⟩, ⟨⟨187363,199073,1870981/10000000,838403/5000000⟩,78,41255950521,4979105⟩,
  ⟨⟨199074,211516,470081/2500000,1686149/10000000⟩,78,41255950521,4986005⟩, ⟨⟨211517,224736,1889667/10000000,423873/2500000⟩,78,41255950521,4872505⟩, ⟨⟨224737,238783,189901/1000000,340967/2000000⟩,78,41255950521,4856905⟩, ⟨⟨238784,253707,1908353/10000000,857089/5000000⟩,78,41255950521,4915449⟩,
  ⟨⟨253708,269564,14982/78125,1723521/10000000⟩,78,41255950521,4884028⟩, ⟨⟨269565,286412,1927039/10000000,13538/78125⟩,78,41255950521,4792663⟩, ⟨⟨286413,304313,968191/5000000,1742207/10000000⟩,77,41109289078,4750110⟩, ⟨⟨304314,323333,486431/2500000,1751549/10000000⟩,77,41109289078,4850596⟩,
  ⟨⟨323334,343542,1955067/10000000,440223/2500000⟩,77,41109289078,4779502⟩, ⟨⟨343543,365014,196441/1000000,354047/2000000⟩,77,41109289078,4743722⟩, ⟨⟨365015,387828,1973753/10000000,889789/5000000⟩,77,41109289078,4662916⟩, ⟨⟨387829,412068,247887/1250000,1788921/10000000⟩,77,41109289078,4701910⟩,
  ⟨⟨412069,437823,1992439/10000000,224783/1250000⟩,77,41109289078,4713033⟩, ⟨⟨437824,465187,1000891/5000000,1807607/10000000⟩,77,41109289078,4609396⟩, ⟨⟨465188,494262,16089/80000,36339/200000⟩,77,41109289078,4642944⟩, ⟨⟨494263,525154,2020467/10000000,456573/2500000⟩,77,41109289078,4636557⟩]

private def bs32 : List PricedBucket := [
  ⟨⟨139,147,75743/1000000,40521/1250000⟩,89,41924257473,7194244⟩, ⟨⟨148,157,38353/500000,332463/10000000⟩,89,41924257473,19703351⟩, ⟨⟨158,167,97137/1250000,17061/500000⟩,89,41924257473,12122992⟩, ⟨⟨168,178,196629/2500000,349543/10000000⟩,89,41924257473,5780346⟩,
  ⟨⟨179,190,796251/10000000,358249/10000000⟩,88,41883418635,11111453⟩, ⟨⟨191,202,806211/10000000,91817/2500000⟩,88,41883418635,20518216⟩, ⟨⟨203,215,203891/2500000,375839/10000000⟩,88,41883418635,4739336⟩, ⟨⟨216,229,206273/2500000,384671/10000000⟩,88,41883418635,13256402⟩,
  ⟨⟨230,244,208683/2500000,393713/10000000⟩,88,41883418635,12625322⟩, ⟨⟨245,260,84443/1000000,201457/5000000⟩,88,41883418635,7875113⟩, ⟨⟨261,277,42707/500000,206117/5000000⟩,88,41883418635,14819897⟩, ⟨⟨278,295,431913/5000000,105409/2500000⟩,88,41883418635,10505255⟩,
  ⟨⟨296,314,54591/625000,431089/10000000⟩,88,41883418635,9667650⟩, ⟨⟨315,334,441503/5000000,55071/1250000⟩,88,41883418635,6175722⟩, ⟨⟨335,355,178491/2000000,450047/10000000⟩,88,41883418635,11547393⟩, ⟨⟨356,378,225447/2500000,459509/10000000⟩,87,41837397070,8191275⟩,
  ⟨⟨379,402,911397/10000000,234677/5000000⟩,87,41837397070,12832838⟩, ⟨⟨403,428,460411/5000000,59889/1250000⟩,87,41837397070,7206917⟩, ⟨⟨429,455,930419/10000000,9783/200000⟩,87,41837397070,11392064⟩, ⟨⟨456,484,234947/2500000,499051/10000000⟩,87,41837397070,10746216⟩,
  ⟨⟨485,515,237313/2500000,509153/10000000⟩,87,41837397070,10046762⟩, ⟨⟨516,548,479381/5000000,259703/5000000⟩,87,41837397070,7508011⟩, ⟨⟨549,583,484139/5000000,66221/1250000⟩,87,41837397070,8813414⟩, ⟨⟨584,620,244441/2500000,540199/10000000⟩,87,41837397070,13238279⟩,
  ⟨⟨621,659,493597/5000000,550669/10000000⟩,87,41837397070,9294495⟩, ⟨⟨660,701,996543/10000000,140287/2500000⟩,87,41837397070,8813686⟩, ⟨⟨702,745,1006013/10000000,71483/1250000⟩,86,41785548538,8240102⟩, ⟨⟨746,792,203069/2000000,291261/5000000⟩,86,41785548538,7831319⟩,
  ⟨⟨793,842,1024723/10000000,593333/10000000⟩,86,41785548538,9764291⟩, ⟨⟨843,895,258527/2500000,604251/10000000⟩,86,41785548538,9197305⟩, ⟨⟨896,951,260867/2500000,615239/10000000⟩,86,41785548538,7550694⟩, ⟨⟨952,1011,1052773/10000000,31313/500000⟩,86,41785548538,8157313⟩,
  ⟨⟨1012,1075,212431/2000000,19921/312500⟩,86,41785548538,10571855⟩, ⟨⟨1076,1143,66973/625000,648821/10000000⟩,86,41785548538,8142839⟩, ⟨⟨1144,1215,540487/5000000,660261/10000000⟩,86,41785548538,7634388⟩, ⟨⟨1216,1291,1090343/10000000,167939/2500000⟩,86,41785548538,9563453⟩,
  ⟨⟨1292,1372,1099649/10000000,85409/1250000⟩,86,41785548538,6807230⟩, ⟨⟨1373,1458,554491/5000000,694919/10000000⟩,86,41785548538,8441521⟩, ⟨⟨1459,1550,279577/2500000,22083/312500⟩,85,41727138458,8660967⟩, ⟨⟨1551,1647,563847/5000000,89821/1250000⟩,85,41727138458,9399668⟩,
  ⟨⟨1648,1750,568503/5000000,182621/2500000⟩,85,41727138458,7642788⟩, ⟨⟨1751,1860,1146311/10000000,74249/1000000⟩,85,41727138458,6124661⟩, ⟨⟨1861,1977,72229/625000,150931/2000000⟩,85,41727138458,7876518⟩, ⟨⟨1978,2101,1165023/10000000,47933/625000⟩,85,41727138458,9330293⟩,
  ⟨⟨2102,2233,293589/2500000,155853/2000000⟩,85,41727138458,6482880⟩, ⟨⟨2234,2373,236741/2000000,395861/5000000⟩,85,41727138458,8699216⟩, ⟨⟨2374,2522,238607/2000000,804251/10000000⟩,85,41727138458,7399808⟩, ⟨⟨2523,2680,601189/5000000,816897/10000000⟩,85,41727138458,7297359⟩,
  ⟨⟨2681,2848,605851/5000000,51851/625000⟩,85,41727138458,9079288⟩, ⟨⟨2849,3027,1221031/10000000,21061/250000⟩,84,41661331600,7150676⟩, ⟨⟨3028,3217,246077/2000000,855397/10000000⟩,84,41661331600,6716808⟩, ⟨⟨3218,3419,619863/5000000,434217/5000000⟩,84,41661331600,7530607⟩,
  ⟨⟨3420,3633,1249071/10000000,110197/1250000⟩,84,41661331600,7923847⟩, ⟨⟨3634,3861,1258387/10000000,35791/400000⟩,84,41661331600,7207710⟩, ⟨⟨3862,4103,79233/625000,227027/2500000⟩,84,41661331600,7535294⟩, ⟨⟨4104,4360,1277057/10000000,921523/10000000⟩,84,41661331600,7090181⟩,
  ⟨⟨4361,4633,64319/500000,935027/10000000⟩,84,41661331600,6456456⟩, ⟨⟨4634,4923,1295701/10000000,474313/5000000⟩,84,41661331600,6932310⟩, ⟨⟨4924,5231,652509/5000000,481159/5000000⟩,84,41661331600,7507207⟩, ⟨⟨5232,5558,1314331/10000000,488051/5000000⟩,84,41661331600,7034912⟩,
  ⟨⟨5559,5906,1323637/10000000,989973/10000000⟩,83,41587183551,7663692⟩, ⟨⟨5907,6276,1332957/10000000,1003963/10000000⟩,83,41587183551,6383141⟩, ⟨⟨6277,6669,1342283/10000000,1018061/10000000⟩,83,41587183551,6659002⟩, ⟨⟨6670,7086,337901/2500000,1032249/10000000⟩,83,41587183551,7276307⟩,
  ⟨⟨7087,7529,1360913/10000000,1046517/10000000⟩,83,41587183551,6151485⟩, ⟨⟨7530,8000,68511/500000,13261/125000⟩,83,41587183551,6845749⟩, ⟨⟨8001,8501,1379533/10000000,21507/200000⟩,83,41587183551,6431806⟩, ⟨⟨8502,9033,173607/1250000,1089933/10000000⟩,83,41587183551,7075653⟩,
  ⟨⟨9034,9598,349543/2500000,276151/2500000⟩,83,41587183551,6660652⟩, ⟨⟨9599,10198,351871/2500000,1119367/10000000⟩,83,41587183551,6875596⟩, ⟨⟨10199,10836,141679/1000000,567109/5000000⟩,83,41587183551,6093279⟩, ⟨⟨10837,11514,178263/1250000,57459/500000⟩,83,41587183551,6447698⟩,
  ⟨⟨11515,12234,1435419/10000000,1164241/10000000⟩,82,41503622899,6144689⟩, ⟨⟨12235,12999,1444729/10000000,9214/78125⟩,82,41503622899,6823885⟩, ⟨⟨13000,13812,727019/5000000,14933/125000⟩,82,41503622899,6415597⟩, ⟨⟨13813,14676,1463349/10000000,1209989/10000000⟩,82,41503622899,5964046⟩,
  ⟨⟨14677,15594,736331/5000000,1225439/10000000⟩,82,41503622899,6612315⟩, ⟨⟨15595,16569,59279/400000,1240987/10000000⟩,82,41503622899,6227285⟩, ⟨⟨16570,17605,372821/2500000,1256627/10000000⟩,82,41503622899,6198442⟩, ⟨⟨17606,18706,1500593/10000000,318091/2500000⟩,82,41503622899,6117740⟩,
  ⟨⟨18707,19876,1509903/10000000,1288201/10000000⟩,82,41503622899,5851391⟩, ⟨⟨19877,21119,303843/2000000,65207/500000⟩,82,41503622899,6104226⟩, ⟨⟨21120,22439,764263/5000000,660087/5000000⟩,82,41503622899,6250260⟩, ⟨⟨22440,23842,192229/1250000,668149/5000000⟩,81,41409423054,6180610⟩,
  ⟨⟨23843,25333,1547141/10000000,54101/400000⟩,81,41409423054,5741168⟩, ⟨⟨25334,26917,389113/2500000,1362277/10000000⟩,81,41409423054,6086417⟩, ⟨⟨26918,28600,1565761/10000000,685793/5000000⟩,81,41409423054,5762349⟩, ⟨⟨28601,30388,157507/1000000,276179/2000000⟩,81,41409423054,5772811⟩,
  ⟨⟨30389,32288,792189/5000000,1390203/10000000⟩,81,41409423054,5716386⟩, ⟨⟨32289,34307,1593687/10000000,174939/1250000⟩,81,41409423054,6164221⟩, ⟨⟨34308,36452,1602997/10000000,704411/5000000⟩,81,41409423054,5574191⟩, ⟨⟨36453,38731,806153/5000000,1418131/10000000⟩,81,41409423054,5833645⟩,
  ⟨⟨38732,41152,810807/5000000,1427439/10000000⟩,81,41409423054,5611517⟩, ⟨⟨41153,43725,1630921/10000000,718373/5000000⟩,81,41409423054,5874708⟩, ⟨⟨43726,46458,164023/1000000,289211/2000000⟩,81,41409423054,5480847⟩, ⟨⟨46459,49362,12887/78125,1455361/10000000⟩,80,41303211854,5594820⟩,
  ⟨⟨49363,52448,1658843/10000000,366167/2500000⟩,80,41303211854,5622968⟩, ⟨⟨52449,55727,1668151/10000000,184247/1250000⟩,80,41303211854,5548835⟩, ⟨⟨55728,59210,1677459/10000000,370821/2500000⟩,80,41303211854,5762217⟩, ⟨⟨59211,62911,337353/2000000,149259/1000000⟩,80,41303211854,5292861⟩,
  ⟨⟨62912,66843,212009/1250000,1501897/10000000⟩,80,41303211854,5398212⟩, ⟨⟨66844,71021,1705377/10000000,755601/5000000⟩,80,41303211854,5428012⟩, ⟨⟨71022,75460,428671/2500000,1520509/10000000⟩,80,41303211854,5464445⟩, ⟨⟨75461,80177,172399/1000000,305963/2000000⟩,80,41303211854,5359944⟩,
  ⟨⟨80178,85189,1733297/10000000,769561/5000000⟩,80,41303211854,5350363⟩, ⟨⟨85190,90514,435651/2500000,1548429/10000000⟩,80,41303211854,5338338⟩, ⟨⟨90515,96172,1751911/10000000,194717/1250000⟩,79,41183472693,5378199⟩, ⟨⟨96173,102183,880609/5000000,1567043/10000000⟩,79,41183472693,5251786⟩,
  ⟨⟨102184,108570,442631/2500000,1576349/10000000⟩,79,41183472693,5134336⟩, ⟨⟨108571,115356,177983/1000000,317131/2000000⟩,79,41183472693,5164286⟩, ⟨⟨115357,122566,1789137/10000000,797481/5000000⟩,79,41183472693,5253404⟩, ⟨⟨122567,130227,1798443/10000000,401067/2500000⟩,79,41183472693,5142999⟩,
  ⟨⟨130228,138367,1807749/10000000,806787/5000000⟩,79,41183472693,5153245⟩, ⟨⟨138368,147015,363411/2000000,10143/62500⟩,79,41183472693,5055145⟩, ⟨⟨147016,156204,1826361/10000000,816093/5000000⟩,79,41183472693,5147221⟩, ⟨⟨156205,165967,1835667/10000000,410373/2500000⟩,79,41183472693,4967828⟩,
  ⟨⟨165968,176340,1844973/10000000,825399/5000000⟩,79,41183472693,4978297⟩, ⟨⟨176341,187362,1854279/10000000,207513/1250000⟩,78,41048906064,5092860⟩, ⟨⟨187363,199073,372717/2000000,166941/1000000⟩,78,41048906064,4979105⟩, ⟨⟨199074,211516,468223/2500000,1678717/10000000⟩,78,41048906064,4986005⟩,
  ⟨⟨211517,224736,941099/5000000,1688023/10000000⟩,78,41048906064,4872505⟩, ⟨⟨224737,238783,118219/625000,1697329/10000000⟩,78,41048906064,4856905⟩, ⟨⟨238784,253707,190081/1000000,341327/2000000⟩,78,41048906064,4915449⟩, ⟨⟨253708,269564,477529/2500000,1715941/10000000⟩,78,41048906064,4884028⟩,
  ⟨⟨269565,286412,959711/5000000,1725247/10000000⟩,78,41048906064,4792663⟩, ⟨⟨286413,304313,241091/1250000,1734553/10000000⟩,78,41048906064,4750110⟩, ⟨⟨304314,323333,969017/5000000,1743859/10000000⟩,78,41048906064,4850596⟩, ⟨⟨323334,343542,97367/500000,350633/2000000⟩,78,41048906064,4779502⟩,
  ⟨⟨343543,365014,978323/5000000,1762471/10000000⟩,78,41048906064,4743722⟩, ⟨⟨365015,387828,15359/78125,1771777/10000000⟩,77,40898614931,4662916⟩, ⟨⟨387829,412068,987629/5000000,1781083/10000000⟩,77,40898614931,4701910⟩, ⟨⟨412069,437823,496141/2500000,1790389/10000000⟩,77,40898614931,4713033⟩,
  ⟨⟨437824,465187,199387/1000000,359939/2000000⟩,77,40898614931,4609396⟩, ⟨⟨465188,494262,80127/400000,1809/10000⟩,77,40898614931,4642944⟩, ⟨⟨494263,525154,2012481/10000000,909153/5000000⟩,77,40898614931,4636557⟩, ⟨⟨525155,557977,2021787/10000000,456903/2500000⟩,77,40898614931,4558027⟩]

private def bs48 : List PricedBucket := [
  ⟨⟨139,147,378061/5000000,323049/10000000⟩,89,41845260863,7194244⟩, ⟨⟨148,157,95717/1250000,331317/10000000⟩,89,41845260863,19703351⟩, ⟨⟨158,167,387877/5000000,170021/5000000⟩,89,41845260863,12122992⟩, ⟨⟨168,178,392579/5000000,348337/10000000⟩,89,41845260863,5780346⟩,
  ⟨⟨179,190,198719/2500000,357013/10000000⟩,89,41845260863,11111453⟩, ⟨⟨191,202,804819/10000000,183/5000⟩,89,41845260863,20518216⟩, ⟨⟨203,215,203539/2500000,187271/5000000⟩,89,41845260863,4739336⟩, ⟨⟨216,229,205917/2500000,76669/2000000⟩,89,41845260863,13256402⟩,
  ⟨⟨230,244,833291/10000000,196177/5000000⟩,88,41803801301,12625322⟩, ⟨⟨245,260,210743/2500000,100381/2500000⟩,88,41803801301,7875113⟩, ⟨⟨261,277,426333/5000000,102703/2500000⟩,88,41803801301,14819897⟩, ⟨⟨278,295,172467/2000000,210091/5000000⟩,88,41803801301,10505255⟩,
  ⟨⟨296,314,871949/10000000,429603/10000000⟩,88,41803801301,9667650⟩, ⟨⟨315,334,440741/5000000,54881/1250000⟩,88,41803801301,6175722⟩, ⟨⟨335,355,445457/5000000,224247/5000000⟩,88,41803801301,11547393⟩, ⟨⟨356,378,900231/10000000,114481/2500000⟩,88,41803801301,8191275⟩,
  ⟨⟨379,402,7108/78125,93547/2000000⟩,88,41803801301,12832838⟩, ⟨⟨403,428,919233/10000000,477459/10000000⟩,88,41803801301,7206917⟩, ⟨⟨429,455,928813/10000000,487463/10000000⟩,88,41803801301,11392064⟩, ⟨⟨456,484,469083/5000000,49733/1000000⟩,87,41757091941,10746216⟩,
  ⟨⟨485,515,947613/10000000,126849/2500000⟩,87,41757091941,10046762⟩, ⟨⟨516,548,957107/10000000,258807/5000000⟩,87,41757091941,7508011⟩, ⟨⟨549,583,483303/5000000,26397/500000⟩,87,41757091941,8813414⟩, ⟨⟨584,620,976077/10000000,16823/312500⟩,87,41757091941,13238279⟩,
  ⟨⟨621,659,98549/1000000,548769/10000000⟩,87,41757091941,9294495⟩, ⟨⟨660,701,994823/10000000,559213/10000000⟩,87,41757091941,8813686⟩, ⟨⟨702,745,251069/2500000,569891/10000000⟩,87,41757091941,8240102⟩, ⟨⟨746,792,126699/1250000,580513/10000000⟩,87,41757091941,7831319⟩,
  ⟨⟨793,842,511477/5000000,295643/5000000⟩,87,41757091941,9764291⟩, ⟨⟨843,895,1032323/10000000,602167/10000000⟩,87,41757091941,9197305⟩, ⟨⟨896,951,520833/5000000,153279/2500000⟩,86,41704480304,7550694⟩, ⟨⟨952,1011,262739/2500000,6241/100000⟩,86,41704480304,8157313⟩,
  ⟨⟨1012,1075,1060321/10000000,635273/10000000⟩,86,41704480304,10571855⟩, ⟨⟨1076,1143,534859/5000000,646583/10000000⟩,86,41704480304,8142839⟩, ⟨⟨1144,1215,269777/2500000,10281/156250⟩,86,41704480304,7634388⟩, ⟨⟨1216,1291,1088461/10000000,669439/10000000⟩,86,41704480304,9563453⟩,
  ⟨⟨1292,1372,4391/40000,340457/5000000⟩,86,41704480304,6807230⟩, ⟨⟨1373,1458,276767/2500000,692523/10000000⟩,86,41704480304,8441521⟩, ⟨⟨1459,1550,1116377/10000000,352109/5000000⟩,86,41704480304,8660967⟩, ⟨⟨1551,1647,1125747/10000000,716089/10000000⟩,86,41704480304,9399668⟩,
  ⟨⟨1648,1750,1135043/10000000,181991/2500000⟩,86,41704480304,7642788⟩, ⟨⟨1751,1860,1144333/10000000,739929/10000000⟩,86,41704480304,6124661⟩, ⟨⟨1861,1977,1153669/10000000,188013/2500000⟩,85,41645222977,7876518⟩, ⟨⟨1978,2101,290753/2500000,382141/5000000⟩,85,41645222977,9330293⟩,
  ⟨⟨2102,2233,1172329/10000000,776577/10000000⟩,85,41645222977,6482880⟩, ⟨⟨2234,2373,1181661/10000000,78899/1000000⟩,85,41645222977,8699216⟩, ⟨⟨2374,2522,47639/400000,200369/2500000⟩,85,41645222977,7399808⟩, ⟨⟨2523,2680,1200303/10000000,1272/15625⟩,85,41645222977,7297359⟩,
  ⟨⟨2681,2848,120961/1000000,413377/5000000⟩,85,41645222977,9079288⟩, ⟨⟨2849,3027,1218923/10000000,419767/5000000⟩,85,41645222977,7150676⟩, ⟨⟨3028,3217,1228261/10000000,426223/5000000⟩,85,41645222977,6716808⟩, ⟨⟨3218,3419,618793/5000000,865439/10000000⟩,85,41645222977,7530607⟩,
  ⟨⟨3420,3633,249383/2000000,175707/2000000⟩,85,41645222977,7923847⟩, ⟨⟨3634,3861,251243/2000000,891689/10000000⟩,84,41578475333,7207710⟩, ⟨⟨3862,4103,63277/500000,56561/625000⟩,84,41578475333,7535294⟩, ⟨⟨4104,4360,1274853/10000000,183669/2000000⟩,84,41578475333,7090181⟩,
  ⟨⟨4361,4633,4013/31250,465901/5000000⟩,84,41578475333,6456456⟩, ⟨⟨4634,4923,161683/1250000,945353/10000000⟩,84,41578475333,6932310⟩, ⟨⟨4924,5231,260553/2000000,479499/5000000⟩,84,41578475333,7507207⟩, ⟨⟨5232,5558,656031/5000000,486367/5000000⟩,84,41578475333,7034912⟩,
  ⟨⟨5559,5906,165169/1250000,493279/5000000⟩,84,41578475333,7663692⟩, ⟨⟨5907,6276,41583/312500,2001/20000⟩,84,41578475333,6383141⟩, ⟨⟨6277,6669,669983/5000000,1014549/10000000⟩,84,41578475333,6659002⟩, ⟨⟨6670,7086,1349271/10000000,1028689/10000000⟩,84,41578475333,7276307⟩,
  ⟨⟨7087,7529,339641/2500000,1042907/10000000⟩,83,41503281398,6151485⟩, ⟨⟨7530,8000,273571/2000000,1057221/10000000⟩,83,41503281398,6845749⟩, ⟨⟨8001,8501,1377151/10000000,1071639/10000000⟩,83,41503281398,6431806⟩, ⟨⟨8502,9033,693229/5000000,1086173/10000000⟩,83,41503281398,7075653⟩,
  ⟨⟨9034,9598,697879/5000000,1100793/10000000⟩,83,41503281398,6660652⟩, ⟨⟨9599,10198,702527/5000000,223101/2000000⟩,83,41503281398,6875596⟩, ⟨⟨10199,10836,282869/2000000,1130307/10000000⟩,83,41503281398,6093279⟩, ⟨⟨10837,11514,711821/5000000,229043/2000000⟩,83,41503281398,6447698⟩,
  ⟨⟨11515,12234,1432941/10000000,46409/400000⟩,83,41503281398,6144689⟩, ⟨⟨12235,12999,288447/2000000,293831/2500000⟩,83,41503281398,6823885⟩, ⟨⟨13000,13812,181441/1250000,1190519/10000000⟩,83,41503281398,6415597⟩, ⟨⟨13813,14676,1460823/10000000,241163/2000000⟩,83,41503281398,5964046⟩,
  ⟨⟨14677,15594,36753/250000,305303/2500000⟩,82,41418556958,6612315⟩, ⟨⟨15595,16569,1479417/10000000,1236707/10000000⟩,82,41418556958,6227285⟩, ⟨⟨16570,17605,1488709/10000000,1252291/10000000⟩,82,41418556958,6198442⟩, ⟨⟨17606,18706,749001/5000000,633987/5000000⟩,82,41418556958,6117740⟩,
  ⟨⟨18707,19876,1507297/10000000,641879/5000000⟩,82,41418556958,5851391⟩, ⟨⟨19877,21119,1516593/10000000,649821/5000000⟩,82,41418556958,6104226⟩, ⟨⟨21120,22439,11921/78125,1315621/10000000⟩,82,41418556958,6250260⟩, ⟨⟨22440,23842,1535177/10000000,166461/1250000⟩,82,41418556958,6180610⟩,
  ⟨⟨23843,25333,154447/1000000,1347859/10000000⟩,82,41418556958,5741168⟩, ⟨⟨25334,26917,310753/2000000,135959/1000000⟩,82,41418556958,6086417⟩, ⟨⟨26918,28600,781529/5000000,1368883/10000000⟩,82,41418556958,5762349⟩, ⟨⟨28601,30388,1572351/10000000,10767/78125⟩,81,41323059520,5772811⟩,
  ⟨⟨30389,32288,1581643/10000000,346867/2500000⟩,81,41323059520,5716386⟩, ⟨⟨32289,34307,198867/1250000,1396761/10000000⟩,81,41323059520,6164221⟩, ⟨⟨34308,36452,160023/1000000,281211/2000000⟩,81,41323059520,5574191⟩, ⟨⟨36453,38731,1609523/10000000,353837/2500000⟩,81,41323059520,5833645⟩,
  ⟨⟨38732,41152,323763/2000000,2226/15625⟩,81,41323059520,5611517⟩, ⟨⟨41153,43725,814053/5000000,1433931/10000000⟩,81,41323059520,5874708⟩, ⟨⟨43726,46458,1637399/10000000,180403/1250000⟩,81,41323059520,5480847⟩, ⟨⟨46459,49362,1646689/10000000,726257/5000000⟩,81,41323059520,5594820⟩,
  ⟨⟨49363,52448,1655979/10000000,365451/2500000⟩,81,41323059520,5622968⟩, ⟨⟨52449,55727,1665271/10000000,183887/1250000⟩,81,41323059520,5548835⟩, ⟨⟨55728,59210,418641/2500000,1480389/10000000⟩,81,41323059520,5762217⟩, ⟨⟨59211,62911,1683853/10000000,744839/5000000⟩,80,41215425247,5292861⟩,
  ⟨⟨62912,66843,211643/1250000,1498969/10000000⟩,80,41215425247,5398212⟩, ⟨⟨66844,71021,1702433/10000000,754129/5000000⟩,80,41215425247,5428012⟩, ⟨⟨71022,75460,427931/2500000,1517549/10000000⟩,80,41215425247,5464445⟩, ⟨⟨75461,80177,860507/5000000,1526839/10000000⟩,80,41215425247,5359944⟩,
  ⟨⟨80178,85189,346061/2000000,153613/1000000⟩,80,41215425247,5350363⟩, ⟨⟨85190,90514,434899/2500000,1545421/10000000⟩,80,41215425247,5338338⟩, ⟨⟨90515,96172,1748887/10000000,194339/1250000⟩,80,41215425247,5378199⟩, ⟨⟨96173,102183,879089/5000000,1564003/10000000⟩,80,41215425247,5251786⟩,
  ⟨⟨102184,108570,441867/2500000,1573293/10000000⟩,80,41215425247,5134336⟩, ⟨⟨108571,115356,888379/5000000,1582583/10000000⟩,80,41215425247,5164286⟩, ⟨⟨115357,122566,27907/156250,1591873/10000000⟩,79,41094144460,5253404⟩, ⟨⟨122567,130227,897669/5000000,1601163/10000000⟩,79,41094144460,5142999⟩,
  ⟨⟨130228,138367,451157/2500000,1610453/10000000⟩,79,41094144460,5153245⟩, ⟨⟨138368,147015,1813919/10000000,50617/312500⟩,79,41094144460,5055145⟩, ⟨⟨147016,156204,227901/1250000,1629033/10000000⟩,79,41094144460,5147221⟩, ⟨⟨156205,165967,1832499/10000000,409581/2500000⟩,79,41094144460,4967828⟩,
  ⟨⟨165968,176340,460447/2500000,1647613/10000000⟩,79,41094144460,4978297⟩, ⟨⟨176341,187362,925539/5000000,1656903/10000000⟩,79,41094144460,5092860⟩, ⟨⟨187363,199073,116273/625000,1666193/10000000⟩,79,41094144460,4979105⟩, ⟨⟨199074,211516,1869659/10000000,418871/2500000⟩,79,41094144460,4986005⟩,
  ⟨⟨211517,224736,1878949/10000000,842387/5000000⟩,79,41094144460,4872505⟩, ⟨⟨224737,238783,1888239/10000000,105879/625000⟩,79,41094144460,4856905⟩, ⟨⟨238784,253707,1897529/10000000,851677/5000000⟩,78,40957978157,4915449⟩, ⟨⟨253708,269564,1906819/10000000,428161/2500000⟩,78,40957978157,4884028⟩,
  ⟨⟨269565,286412,1916109/10000000,860967/5000000⟩,78,40957978157,4792663⟩, ⟨⟨286413,304313,962699/5000000,1731223/10000000⟩,78,40957978157,4750110⟩, ⟨⟨304314,323333,60459/312500,1740513/10000000⟩,78,40957978157,4850596⟩, ⟨⟨323334,343542,971989/5000000,1749803/10000000⟩,78,40957978157,4779502⟩,
  ⟨⟨343543,365014,488317/2500000,1759093/10000000⟩,78,40957978157,4743722⟩, ⟨⟨365015,387828,981279/5000000,1768383/10000000⟩,78,40957978157,4662916⟩, ⟨⟨387829,412068,246481/1250000,1777673/10000000⟩,78,40957978157,4701910⟩, ⟨⟨412069,437823,990569/5000000,1786963/10000000⟩,78,40957978157,4713033⟩,
  ⟨⟨437824,465187,497607/2500000,1796253/10000000⟩,78,40957978157,4609396⟩, ⟨⟨465188,494262,1999717/10000000,902771/5000000⟩,77,40806092972,4642944⟩, ⟨⟨494263,525154,2009007/10000000,113427/625000⟩,77,40806092972,4636557⟩, ⟨⟨525155,557977,2018297/10000000,912061/5000000⟩,77,40806092972,4558027⟩]

private def bs55 : List PricedBucket := [
  ⟨⟨139,147,15063/200000,64103/2000000⟩,89,41667493326,7194244⟩, ⟨⟨148,157,381363/5000000,328717/10000000⟩,89,41667493326,19703351⟩, ⟨⟨158,167,154541/2000000,2699/80000⟩,89,41667493326,12122992⟩, ⟨⟨168,178,97759/1250000,86401/2500000⟩,89,41667493326,5780346⟩,
  ⟨⟨179,190,98969/1250000,88553/2500000⟩,89,41667493326,11111453⟩, ⟨⟨191,202,100207/1250000,363129/10000000⟩,89,41667493326,20518216⟩, ⟨⟨203,215,202739/2500000,371603/10000000⟩,89,41667493326,4739336⟩, ⟨⟨216,229,820431/10000000,190169/5000000⟩,89,41667493326,13256402⟩,
  ⟨⟨230,244,12969/156250,97319/2500000⟩,89,41667493326,12625322⟩, ⟨⟨245,260,839659/10000000,199187/5000000⟩,89,41667493326,7875113⟩, ⟨⟨261,277,169863/2000000,407589/10000000⟩,88,41624615289,14819897⟩, ⟨⟨278,295,429473/5000000,208443/5000000⟩,88,41624615289,10505255⟩,
  ⟨⟨296,314,434261/5000000,426233/10000000⟩,88,41624615289,9667650⟩, ⟨⟨315,334,878017/10000000,435603/10000000⟩,88,41624615289,6175722⟩, ⟨⟨335,355,887413/10000000,27811/625000⟩,88,41624615289,11547393⟩, ⟨⟨356,378,896693/10000000,454331/10000000⟩,88,41624615289,8191275⟩,
  ⟨⟨379,402,113281/1250000,232033/5000000⟩,88,41624615289,12832838⟩, ⟨⟨403,428,45781/500000,236857/5000000⟩,88,41624615289,7206917⟩, ⟨⟨429,455,462581/5000000,483639/10000000⟩,88,41624615289,11392064⟩, ⟨⟨456,484,467239/5000000,123357/2500000⟩,88,41624615289,10746216⟩,
  ⟨⟨485,515,943889/10000000,62927/1250000⟩,88,41624615289,10046762⟩, ⟨⟨516,548,476673/5000000,256777/5000000⟩,87,41576334403,7508011⟩, ⟨⟨549,583,962807/10000000,261899/5000000⟩,87,41576334403,8813414⟩, ⟨⟨584,620,12153/125000,16691/312500⟩,87,41576334403,13238279⟩,
  ⟨⟨621,659,981617/10000000,34029/625000⟩,87,41576334403,9294495⟩, ⟨⟨660,701,990913/10000000,277413/5000000⟩,87,41576334403,8813686⟩, ⟨⟨702,745,1000329/10000000,28271/500000⟩,87,41576334403,8240102⟩, ⟨⟨746,792,126201/1250000,287979/5000000⟩,87,41576334403,7831319⟩,
  ⟨⟨793,842,1018933/10000000,586647/10000000⟩,87,41576334403,9764291⟩, ⟨⟨843,895,514133/5000000,597443/10000000⟩,87,41576334403,9197305⟩, ⟨⟨896,951,259393/2500000,304153/5000000⟩,87,41576334403,7550694⟩, ⟨⟨952,1011,41873/400000,154801/2500000⟩,87,41576334403,8157313⟩,
  ⟨⟨1012,1075,528077/5000000,630289/10000000⟩,86,41521979544,10571855⟩, ⟨⟨1076,1143,532757/5000000,64151/1000000⟩,86,41521979544,8142839⟩, ⟨⟨1144,1215,1074867/10000000,326411/5000000⟩,86,41521979544,7634388⟩, ⟨⟨1216,1291,1084183/10000000,664187/10000000⟩,86,41521979544,9563453⟩,
  ⟨⟨1292,1372,273359/2500000,675573/10000000⟩,86,41521979544,6807230⟩, ⟨⟨1373,1458,1102717/10000000,68709/1000000⟩,86,41521979544,8441521⟩, ⟨⟨1459,1550,111199/1000000,349347/5000000⟩,86,41521979544,8660967⟩, ⟨⟨1551,1647,1121323/10000000,88809/1250000⟩,86,41521979544,9399668⟩,
  ⟨⟨1648,1750,565291/5000000,722253/10000000⟩,86,41521979544,7642788⟩, ⟨⟨1751,1860,227967/2000000,183531/2500000⟩,86,41521979544,6124661⟩, ⟨⟨1861,1977,574567/5000000,746151/10000000⟩,86,41521979544,7876518⟩, ⟨⟨1978,2101,1158441/10000000,379143/5000000⟩,85,41460787230,9330293⟩,
  ⟨⟨2102,2233,1167721/10000000,192621/2500000⟩,85,41460787230,6482880⟩, ⟨⟨2234,2373,1177017/10000000,1957/25000⟩,85,41460787230,8699216⟩, ⟨⟨2374,2522,593147/5000000,795189/10000000⟩,85,41460787230,7399808⟩, ⟨⟨2523,2680,239117/2000000,807693/10000000⟩,85,41460787230,7297359⟩,
  ⟨⟨2681,2848,150607/1250000,205067/2500000⟩,85,41460787230,9079288⟩, ⟨⟨2849,3027,1214133/10000000,208237/2500000⟩,85,41460787230,7150676⟩, ⟨⟨3028,3217,1223433/10000000,422879/5000000⟩,85,41460787230,6716808⟩, ⟨⟨3218,3419,616361/5000000,858649/10000000⟩,85,41460787230,7530607⟩,
  ⟨⟨3420,3633,621007/5000000,871643/10000000⟩,85,41460787230,7923847⟩, ⟨⟨3634,3861,625639/5000000,442347/5000000⟩,85,41460787230,7207710⟩, ⟨⟨3862,4103,630283/5000000,897877/10000000⟩,85,41460787230,7535294⟩, ⟨⟨4104,4360,634921/5000000,45557/500000⟩,84,41391891192,7090181⟩,
  ⟨⟨4361,4633,1279113/10000000,231123/2500000⟩,84,41391891192,6456456⟩, ⟨⟨4634,4923,64419/500000,937937/10000000⟩,84,41391891192,6932310⟩, ⟨⟨4924,5231,259529/2000000,38059/400000⟩,84,41391891192,7507207⟩, ⟨⟨5232,5558,653453/5000000,60319/625000⟩,84,41391891192,7034912⟩,
  ⟨⟨5559,5906,1316159/10000000,978819/10000000⟩,84,41391891192,7663692⟩, ⟨⟨5907,6276,662713/5000000,992651/10000000⟩,84,41391891192,6383141⟩, ⟨⟨6277,6669,1334699/10000000,1006589/10000000⟩,84,41391891192,6659002⟩, ⟨⟨6670,7086,41999/312500,510309/5000000⟩,84,41391891192,7276307⟩,
  ⟨⟨7087,7529,169153/1250000,41389/400000⟩,84,41391891192,6151485⟩, ⟨⟨7530,8000,1362479/10000000,1048927/10000000⟩,84,41391891192,6845749⟩, ⟨⟨8001,8501,1371739/10000000,1063233/10000000⟩,83,41314309284,6431806⟩, ⟨⟨8502,9033,1381009/10000000,269413/2500000⟩,83,41314309284,7075653⟩,
  ⟨⟨9034,9598,1390273/10000000,1092159/10000000⟩,83,41314309284,6660652⟩, ⟨⟨9599,10198,349883/2500000,553377/5000000⟩,83,41314309284,6875596⟩, ⟨⟨10199,10836,704393/5000000,1121439/10000000⟩,83,41314309284,6093279⟩, ⟨⟨10837,11514,1418047/10000000,1136231/10000000⟩,83,41314309284,6447698⟩,
  ⟨⟨11515,12234,1427309/10000000,1151123/10000000⟩,83,41314309284,6144689⟩, ⟨⟨12235,12999,718283/5000000,1166103/10000000⟩,83,41314309284,6823885⟩, ⟨⟨13000,13812,1445823/10000000,1181179/10000000⟩,83,41314309284,6415597⟩, ⟨⟨13813,14676,727541/5000000,299089/2500000⟩,83,41314309284,5964046⟩,
  ⟨⟨14677,15594,732171/5000000,75727/625000⟩,83,41314309284,6612315⟩, ⟨⟨15595,16569,736801/5000000,306751/2500000⟩,83,41314309284,6227285⟩, ⟨⟨16570,17605,741429/5000000,1242467/10000000⟩,82,41226927799,6198442⟩, ⟨⟨17606,18706,298423/2000000,314507/2500000⟩,82,41226927799,6117740⟩,
  ⟨⟨18707,19876,1501373/10000000,1273687/10000000⟩,82,41226927799,5851391⟩, ⟨⟨19877,21119,188829/1250000,257889/2000000⟩,82,41226927799,6104226⟩, ⟨⟨21120,22439,151989/1000000,1305299/10000000⟩,82,41226927799,6250260⟩, ⟨⟨22440,23842,191143/1250000,660621/5000000⟩,82,41226927799,6180610⟩,
  ⟨⟨23843,25333,1923/12500,668643/5000000⟩,82,41226927799,5741168⟩, ⟨⟨25334,26917,773829/5000000,1353429/10000000⟩,82,41226927799,6086417⟩, ⟨⟨26918,28600,311383/2000000,68137/500000⟩,82,41226927799,5762349⟩, ⟨⟨28601,30388,1566171/10000000,342999/2500000⟩,82,41226927799,5772811⟩,
  ⟨⟨30389,32288,1575427/10000000,345313/2500000⟩,82,41226927799,5716386⟩, ⟨⟨32289,34307,1584683/10000000,347627/2500000⟩,81,41128468225,6164221⟩, ⟨⟨34308,36452,79697/500000,279953/2000000⟩,81,41128468225,5574191⟩, ⟨⟨36453,38731,1603197/10000000,704511/5000000⟩,81,41128468225,5833645⟩,
  ⟨⟨38732,41152,1612453/10000000,709139/5000000⟩,81,41128468225,5611517⟩, ⟨⟨41153,43725,1621707/10000000,356883/2500000⟩,81,41128468225,5874708⟩, ⟨⟨43726,46458,1630963/10000000,359197/2500000⟩,81,41128468225,5480847⟩, ⟨⟨46459,49362,1640217/10000000,723021/5000000⟩,81,41128468225,5594820⟩,
  ⟨⟨49363,52448,1649471/10000000,22739/156250⟩,81,41128468225,5622968⟩, ⟨⟨52449,55727,829363/5000000,1464551/10000000⟩,81,41128468225,5548835⟩, ⟨⟨55728,59210,833991/5000000,1473807/10000000⟩,81,41128468225,5762217⟩, ⟨⟨59211,62911,335447/2000000,74153/500000⟩,81,41128468225,5292861⟩,
  ⟨⟨62912,66843,1686489/10000000,746157/5000000⟩,81,41128468225,5398212⟩, ⟨⟨66844,71021,847871/5000000,1501567/10000000⟩,80,41017612232,5428012⟩, ⟨⟨71022,75460,426249/2500000,1510821/10000000⟩,80,41017612232,5464445⟩, ⟨⟨75461,80177,6857/40000,60803/400000⟩,80,41017612232,5359944⟩,
  ⟨⟨80178,85189,107719/625000,1529329/10000000⟩,80,41017612232,5350363⟩, ⟨⟨85190,90514,1732759/10000000,192323/1250000⟩,80,41017612232,5338338⟩, ⟨⟨90515,96172,1742013/10000000,773919/5000000⟩,80,41017612232,5378199⟩, ⟨⟨96173,102183,1751267/10000000,389273/2500000⟩,80,41017612232,5251786⟩,
  ⟨⟨102184,108570,1760521/10000000,783173/5000000⟩,80,41017612232,5134336⟩, ⟨⟨108571,115356,70791/400000,3939/25000⟩,80,41017612232,5164286⟩, ⟨⟨115357,122566,444757/2500000,1584853/10000000⟩,80,41017612232,5253404⟩, ⟨⟨122567,130227,894141/5000000,1594107/10000000⟩,80,41017612232,5142999⟩,
  ⟨⟨130228,138367,56173/312500,1603361/10000000⟩,79,40892857643,5153245⟩, ⟨⟨138368,147015,180679/1000000,322523/2000000⟩,79,40892857643,5055145⟩, ⟨⟨147016,156204,1816043/10000000,405467/2500000⟩,79,40892857643,5147221⟩, ⟨⟨156205,165967,114081/625000,1631121/10000000⟩,79,40892857643,4967828⟩,
  ⟨⟨165968,176340,36691/200000,13123/80000⟩,79,40892857643,4978297⟩, ⟨⟨176341,187362,1843803/10000000,412407/2500000⟩,79,40892857643,5092860⟩, ⟨⟨187363,199073,1853057/10000000,829441/5000000⟩,79,40892857643,4979105⟩, ⟨⟨199074,211516,1862311/10000000,208517/1250000⟩,79,40892857643,4986005⟩,
  ⟨⟨211517,224736,467891/2500000,1677389/10000000⟩,79,40892857643,4872505⟩, ⟨⟨224737,238783,940409/5000000,1686643/10000000⟩,79,40892857643,4856905⟩, ⟨⟨238784,253707,1890071/10000000,211987/1250000⟩,79,40892857643,4915449⟩, ⟨⟨253708,269564,75973/400000,34103/200000⟩,78,40753086734,4884028⟩,
  ⟨⟨269565,286412,954289/5000000,1714403/10000000⟩,78,40753086734,4792663⟩, ⟨⟨286413,304313,1917831/10000000,215457/1250000⟩,78,40753086734,4750110⟩, ⟨⟨304314,323333,481771/2500000,1732909/10000000⟩,78,40753086734,4850596⟩, ⟨⟨323334,343542,968169/5000000,1742163/10000000⟩,78,40753086734,4779502⟩,
  ⟨⟨343543,365014,1945591/10000000,218927/1250000⟩,78,40753086734,4743722⟩, ⟨⟨365015,387828,390969/2000000,176067/1000000⟩,78,40753086734,4662916⟩, ⟨⟨387829,412068,982049/5000000,1769923/10000000⟩,78,40753086734,4701910⟩, ⟨⟨412069,437823,1973351/10000000,222397/1250000⟩,78,40753086734,4713033⟩,
  ⟨⟨437824,465187,396521/2000000,178843/1000000⟩,78,40753086734,4609396⟩, ⟨⟨465188,494262,995929/5000000,1797683/10000000⟩,78,40753086734,4642944⟩, ⟨⟨494263,525154,2001111/10000000,225867/1250000⟩,78,40753086734,4636557⟩, ⟨⟨525155,557977,402073/2000000,181619/1000000⟩,77,40597609604,4558027⟩,
  ⟨⟨557978,592851,1009809/5000000,1825443/10000000⟩,77,40597609604,4583020⟩]

private def bs71 : List PricedBucket := [
  ⟨⟨139,147,375009/5000000,63571/2000000⟩,90,41519737654,7194244⟩, ⟨⟨148,157,379777/5000000,325989/10000000⟩,90,41519737654,19703351⟩, ⟨⟨158,167,192373/2500000,13383/400000⟩,90,41519737654,12122992⟩, ⟨⟨168,178,38941/500000,21421/625000⟩,89,41480291667,5780346⟩,
  ⟨⟨179,190,39423/500000,351273/10000000⟩,89,41480291667,11111453⟩, ⟨⟨191,202,798323/10000000,90029/2500000⟩,89,41480291667,20518216⟩, ⟨⟨203,215,25237/312500,9213/250000⟩,89,41480291667,4739336⟩, ⟨⟨216,229,817019/10000000,377181/10000000⟩,89,41480291667,13256402⟩,
  ⟨⟨230,244,206641/2500000,77209/2000000⟩,89,41480291667,12625322⟩, ⟨⟨245,260,836167/10000000,395067/10000000⟩,89,41480291667,7875113⟩, ⟨⟨261,277,845783/10000000,202103/5000000⟩,89,41480291667,14819897⟩, ⟨⟨278,295,427687/5000000,206713/5000000⟩,89,41480291667,10505255⟩,
  ⟨⟨296,314,86491/1000000,84539/2000000⟩,89,41480291667,9667650⟩, ⟨⟨315,334,437183/5000000,107997/2500000⟩,89,41480291667,6175722⟩, ⟨⟨335,355,441861/5000000,220641/5000000⟩,88,41435886636,11547393⟩, ⟨⟨356,378,223241/2500000,450561/10000000⟩,88,41435886636,8191275⟩,
  ⟨⟨379,402,11281/125000,92043/2000000⟩,88,41435886636,12832838⟩, ⟨⟨403,428,227953/2500000,469781/10000000⟩,88,41435886636,7206917⟩, ⟨⟨429,455,184263/2000000,3837/80000⟩,88,41435886636,11392064⟩, ⟨⟨456,484,29081/312500,122333/2500000⟩,88,41435886636,10746216⟩,
  ⟨⟨485,515,234991/2500000,249619/5000000⟩,88,41435886636,10046762⟩, ⟨⟨516,548,949381/10000000,509291/10000000⟩,88,41435886636,7508011⟩, ⟨⟨549,583,239701/2500000,129863/2500000⟩,88,41435886636,8813414⟩, ⟨⟨584,620,968197/10000000,529679/10000000⟩,88,41435886636,13238279⟩,
  ⟨⟨621,659,488767/5000000,67493/1250000⟩,88,41435886636,9294495⟩, ⟨⟨660,701,123349/1250000,27511/500000⟩,87,41385914366,8813686⟩, ⟨⟨702,745,996169/10000000,560727/10000000⟩,87,41385914366,8240102⟩, ⟨⟨746,792,100541/1000000,285589/5000000⟩,87,41385914366,7831319⟩,
  ⟨⟨793,842,126837/1250000,290889/5000000⟩,87,41385914366,9764291⟩, ⟨⟨843,895,102399/1000000,148121/2500000⟩,87,41385914366,9197305⟩, ⟨⟨896,951,516629/5000000,301629/5000000⟩,87,41385914366,7550694⟩, ⟨⟨952,1011,130309/1250000,122813/2000000⟩,87,41385914366,8157313⟩,
  ⟨⟨1012,1075,525881/5000000,312529/5000000⟩,87,41385914366,10571855⟩, ⟨⟨1076,1143,1061083/10000000,318093/5000000⟩,87,41385914366,8142839⟩, ⟨⟨1144,1215,1070397/10000000,161851/2500000⟩,87,41385914366,7634388⟩, ⟨⟨1216,1291,539837/5000000,329337/5000000⟩,87,41385914366,9563453⟩,
  ⟨⟨1292,1372,1088889/10000000,334983/5000000⟩,86,41329683888,6807230⟩, ⟨⟨1373,1458,1098131/10000000,681387/10000000⟩,86,41329683888,8441521⟩, ⟨⟨1459,1550,553683/5000000,21653/312500⟩,86,41329683888,8660967⟩, ⟨⟨1551,1647,55833/500000,28183/400000⟩,86,41329683888,9399668⟩,
  ⟨⟨1648,1750,28147/250000,358129/5000000⟩,86,41329683888,7642788⟩, ⟨⟨1751,1860,227019/2000000,728031/10000000⟩,86,41329683888,6124661⟩, ⟨⟨1861,1977,286089/2500000,739959/10000000⟩,86,41329683888,7876518⟩, ⟨⟨1978,2101,1153623/10000000,93999/1250000⟩,86,41329683888,9330293⟩,
  ⟨⟨2102,2233,232573/2000000,764089/10000000⟩,86,41329683888,6482880⟩, ⟨⟨2234,2373,586061/5000000,776303/10000000⟩,86,41329683888,8699216⟩, ⟨⟨2374,2522,1181361/10000000,788589/10000000⟩,86,41329683888,7399808⟩, ⟨⟨2523,2680,1190613/10000000,800989/10000000⟩,86,41329683888,7297359⟩,
  ⟨⟨2681,2848,599923/5000000,813461/10000000⟩,85,41266410283,9079288⟩, ⟨⟨2849,3027,302271/2500000,165207/2000000⟩,85,41266410283,7150676⟩, ⟨⟨3028,3217,609173/5000000,838739/10000000⟩,85,41266410283,6716808⟩, ⟨⟨3218,3419,306899/2500000,851523/10000000⟩,85,41266410283,7530607⟩,
  ⟨⟨3420,3633,1236849/10000000,108051/1250000⟩,85,41266410283,7923847⟩, ⟨⟨3634,3861,623037/5000000,877351/10000000⟩,85,41266410283,7207710⟩, ⟨⟨3862,4103,313831/2500000,35617/400000⟩,85,41266410283,7535294⟩, ⟨⟨4104,4360,1264561/10000000,903577/10000000⟩,85,41266410283,7090181⟩,
  ⟨⟨4361,4633,636897/5000000,45841/500000⟩,85,41266410283,6456456⟩, ⟨⟨4634,4923,1283023/10000000,930153/10000000⟩,85,41266410283,6932310⟩, ⟨⟨4924,5231,1292249/10000000,471789/5000000⟩,85,41266410283,7507207⟩, ⟨⟨5232,5558,1301471/10000000,478547/5000000⟩,84,41195203800,7034912⟩,
  ⟨⟨5559,5906,262137/2000000,485347/5000000⟩,84,41195203800,7663692⟩, ⟨⟨5907,6276,263983/2000000,984413/10000000⟩,84,41195203800,6383141⟩, ⟨⟨6277,6669,1329149/10000000,199647/2000000⟩,84,41195203800,6659002⟩, ⟨⟨6670,7086,1338379/10000000,1012147/10000000⟩,84,41195203800,7276307⟩,
  ⟨⟨7087,7529,1347597/10000000,513069/5000000⟩,84,41195203800,6151485⟩, ⟨⟨7530,8000,1356813/10000000,1040221/10000000⟩,84,41195203800,6845749⟩, ⟨⟨8001,8501,273207/2000000,1054409/10000000⟩,84,41195203800,6431806⟩, ⟨⟨8502,9033,687633/5000000,267177/2500000⟩,84,41195203800,7075653⟩,
  ⟨⟨9034,9598,1384491/10000000,1083093/10000000⟩,84,41195203800,6660652⟩, ⟨⟨9599,10198,87107/625000,1097569/10000000⟩,84,41195203800,6875596⟩, ⟨⟨10199,10836,1402927/10000000,111213/1000000⟩,83,41115054417,6093279⟩, ⟨⟨10837,11514,28243/200000,1126801/10000000⟩,83,41115054417,6447698⟩,
  ⟨⟨11515,12234,710687/5000000,1141569/10000000⟩,83,41115054417,6144689⟩, ⟨⟨12235,12999,22353/156250,144553/1250000⟩,83,41115054417,6823885⟩, ⟨⟨13000,13812,1439811/10000000,1171377/10000000⟩,83,41115054417,6415597⟩, ⟨⟨13813,14676,1449031/10000000,1186427/10000000⟩,83,41115054417,5964046⟩,
  ⟨⟨14677,15594,1458253/10000000,150197/1250000⟩,83,41115054417,6612315⟩, ⟨⟨15595,16569,733737/5000000,60841/500000⟩,83,41115054417,6227285⟩, ⟨⟨16570,17605,369173/2500000,246431/2000000⟩,83,41115054417,6198442⟩, ⟨⟨17606,18706,148591/1000000,623793/5000000⟩,83,41115054417,6117740⟩,
  ⟨⟨18707,19876,1495129/10000000,252623/2000000⟩,83,41115054417,5851391⟩, ⟨⟨19877,21119,30087/200000,1278743/10000000⟩,83,41115054417,6104226⟩, ⟨⟨21120,22439,151357/1000000,647233/5000000⟩,82,41024816329,6250260⟩, ⟨⟨22440,23842,304557/2000000,327569/2500000⟩,82,41024816329,6180610⟩,
  ⟨⟨23843,25333,1532003/10000000,1326187/10000000⟩,82,41024816329,5741168⟩, ⟨⟨25334,26917,770611/5000000,335549/2500000⟩,82,41024816329,6086417⟩, ⟨⟨26918,28600,38761/250000,271253/2000000⟩,82,41024816329,5762349⟩, ⟨⟨28601,30388,779829/5000000,1365483/10000000⟩,82,41024816329,5772811⟩,
  ⟨⟨30389,32288,12551/80000,13747/100000⟩,82,41024816329,5716386⟩, ⟨⟨32289,34307,1578093/10000000,691959/5000000⟩,82,41024816329,6164221⟩, ⟨⟨34308,36452,99207/625000,1393137/10000000⟩,82,41024816329,5574191⟩, ⟨⟨36453,38731,159653/1000000,280471/2000000⟩,82,41024816329,5833645⟩,
  ⟨⟨38732,41152,1605747/10000000,352893/2500000⟩,82,41024816329,5611517⟩, ⟨⟨41153,43725,1614963/10000000,355197/2500000⟩,81,40923172834,5874708⟩, ⟨⟨43726,46458,1624181/10000000,715003/5000000⟩,81,40923172834,5480847⟩, ⟨⟨46459,49362,408349/2500000,1439221/10000000⟩,81,40923172834,5594820⟩,
  ⟨⟨49363,52448,410653/2500000,1448437/10000000⟩,81,40923172834,5622968⟩, ⟨⟨52449,55727,1651829/10000000,728827/5000000⟩,81,40923172834,5548835⟩, ⟨⟨55728,59210,830523/5000000,1466871/10000000⟩,81,40923172834,5762217⟩, ⟨⟨59211,62911,1670261/10000000,738043/5000000⟩,81,40923172834,5292861⟩,
  ⟨⟨62912,66843,419869/2500000,1485301/10000000⟩,81,40923172834,5398212⟩, ⟨⟨66844,71021,1688691/10000000,373629/2500000⟩,81,40923172834,5428012⟩, ⟨⟨71022,75460,848953/5000000,1503731/10000000⟩,81,40923172834,5464445⟩, ⟨⟨75461,80177,1707121/10000000,756473/5000000⟩,81,40923172834,5359944⟩,
  ⟨⟨80178,85189,1716337/10000000,761081/5000000⟩,81,40923172834,5350363⟩, ⟨⟨85190,90514,1725553/10000000,765689/5000000⟩,80,40808902801,5338338⟩, ⟨⟨90515,96172,1734769/10000000,770297/5000000⟩,80,40808902801,5378199⟩, ⟨⟨96173,102183,348797/2000000,154981/1000000⟩,80,40808902801,5251786⟩,
  ⟨⟨102184,108570,4383/25000,62361/400000⟩,80,40808902801,5134336⟩, ⟨⟨108571,115356,352483/2000000,19603/125000⟩,80,40808902801,5164286⟩, ⟨⟨115357,122566,177163/1000000,315491/2000000⟩,80,40808902801,5253404⟩, ⟨⟨122567,130227,356169/2000000,158667/1000000⟩,80,40808902801,5142999⟩,
  ⟨⟨130228,138367,1790061/10000000,797943/5000000⟩,80,40808902801,5153245⟩, ⟨⟨138368,147015,449819/2500000,1605101/10000000⟩,80,40808902801,5055145⟩, ⟨⟨147016,156204,1808491/10000000,403579/2500000⟩,80,40808902801,5147221⟩, ⟨⟨156205,165967,908853/5000000,1623531/10000000⟩,80,40808902801,4967828⟩,
  ⟨⟨165968,176340,1826921/10000000,816373/5000000⟩,79,40680483053,4978297⟩, ⟨⟨176341,187362,229517/1250000,1641961/10000000⟩,79,40680483053,5092860⟩, ⟨⟨187363,199073,1845351/10000000,206397/1250000⟩,79,40680483053,4979105⟩, ⟨⟨199074,211516,927283/5000000,1660391/10000000⟩,79,40680483053,4986005⟩,
  ⟨⟨211517,224736,1863781/10000000,834803/5000000⟩,79,40680483053,4872505⟩, ⟨⟨224737,238783,468249/2500000,1678821/10000000⟩,79,40680483053,4856905⟩, ⟨⟨238784,253707,470553/2500000,1688037/10000000⟩,79,40680483053,4915449⟩, ⟨⟨253708,269564,945713/5000000,1697251/10000000⟩,79,40680483053,4884028⟩,
  ⟨⟨269565,286412,1900641/10000000,853233/5000000⟩,79,40680483053,4792663⟩, ⟨⟨286413,304313,59683/312500,1715681/10000000⟩,79,40680483053,4750110⟩, ⟨⟨304314,323333,1919071/10000000,53903/312500⟩,79,40680483053,4850596⟩, ⟨⟨323334,343542,385657/2000000,173411/1000000⟩,79,40680483053,4779502⟩,
  ⟨⟨343543,365014,31/160,69733/400000⟩,78,40536908983,4743722⟩, ⟨⟨365015,387828,389343/2000000,87627/500000⟩,78,40536908983,4662916⟩, ⟨⟨387829,412068,195593/1000000,352351/2000000⟩,78,40536908983,4701910⟩, ⟨⟨412069,437823,393029/2000000,177097/1000000⟩,78,40536908983,4713033⟩,
  ⟨⟨437824,465187,49359/250000,356037/2000000⟩,78,40536908983,4609396⟩, ⟨⟨465188,494262,79343/400000,8947/50000⟩,78,40536908983,4642944⟩, ⟨⟨494263,525154,199279/1000000,359723/2000000⟩,78,40536908983,4636557⟩, ⟨⟨525155,557977,400401/2000000,180783/1000000⟩,78,40536908983,4558027⟩,
  ⟨⟨557978,592851,100561/500000,363409/2000000⟩,78,40536908983,4583020⟩, ⟨⟨592852,629905,1010217/5000000,1826259/10000000⟩,78,40536908983,4543484⟩]

private def bs88 : List PricedBucket := [
  ⟨⟨148,157,47241/625000,161411/5000000⟩,90,41301230146,19703351⟩, ⟨⟨158,167,382873/5000000,13253/400000⟩,90,41301230146,12122992⟩, ⟨⟨168,178,193757/2500000,169703/5000000⟩,90,41301230146,5780346⟩, ⟨⟨179,190,784621/10000000,17393/500000⟩,90,41301230146,11111453⟩,
  ⟨⟨191,202,198609/2500000,178309/5000000⟩,90,41301230146,20518216⟩, ⟨⟨203,215,200913/2500000,18247/500000⟩,90,41301230146,4739336⟩, ⟨⟨216,229,813041/10000000,373517/10000000⟩,89,41260121315,13256402⟩, ⟨⟨230,244,41127/500000,47787/1250000⟩,89,41260121315,12625322⟩,
  ⟨⟨245,260,26003/312500,39123/1000000⟩,89,41260121315,7875113⟩, ⟨⟨261,277,168333/2000000,10007/250000⟩,89,41260121315,14819897⟩, ⟨⟨278,295,851209/10000000,409409/10000000⟩,89,41260121315,10505255⟩, ⟨⟨296,314,860699/10000000,418589/10000000⟩,89,41260121315,9667650⟩,
  ⟨⟨315,334,870109/10000000,26737/625000⟩,89,41260121315,6175722⟩, ⟨⟨335,355,43971/500000,109249/2500000⟩,89,41260121315,11547393⟩, ⟨⟨356,378,111077/1250000,55773/1250000⟩,89,41260121315,8191275⟩, ⟨⟨379,402,449043/5000000,7121/156250⟩,89,41260121315,12832838⟩,
  ⟨⟨403,428,907373/10000000,465219/10000000⟩,89,41260121315,7206917⟩, ⟨⟨429,455,91683/1000000,237483/5000000⟩,88,41213876102,11392064⟩, ⟨⟨456,484,463031/5000000,24229/500000⟩,88,41213876102,10746216⟩, ⟨⟨485,515,935387/10000000,123597/2500000⟩,88,41213876102,10046762⟩,
  ⟨⟨516,548,944759/10000000,100869/2000000⟩,88,41213876102,7508011⟩, ⟨⟨549,583,119267/1250000,257203/5000000⟩,88,41213876102,8813414⟩, ⟨⟨584,620,240871/2500000,104907/2000000⟩,88,41213876102,13238279⟩, ⟨⟨621,659,38911/400000,5347/100000⟩,88,41213876102,9294495⟩,
  ⟨⟨660,701,245497/2500000,136219/2500000⟩,88,41213876102,8813686⟩, ⟨⟨702,745,24783/250000,555281/10000000⟩,88,41213876102,8240102⟩, ⟨⟨746,792,200103/2000000,56563/1000000⟩,88,41213876102,7831319⟩, ⟨⟨793,842,252439/2500000,576127/10000000⟩,88,41213876102,9764291⟩,
  ⟨⟨843,895,254751/2500000,73341/1250000⟩,87,41161866053,9197305⟩, ⟨⟨896,951,1028227/10000000,298699/5000000⟩,87,41161866053,7550694⟩, ⟨⟨952,1011,1037397/10000000,608101/10000000⟩,87,41161866053,8157313⟩, ⟨⟨1012,1075,1046641/10000000,309493/5000000⟩,87,41161866053,10571855⟩,
  ⟨⟨1076,1143,1055917/10000000,315003/5000000⟩,87,41161866053,8142839⟩, ⟨⟨1144,1215,532593/5000000,160279/2500000⟩,87,41161866053,7634388⟩, ⟨⟨1216,1291,537209/5000000,652277/10000000⟩,87,41161866053,9563453⟩, ⟨⟨1292,1372,270897/2500000,663459/10000000⟩,87,41161866053,6807230⟩,
  ⟨⟨1373,1458,218557/2000000,674769/10000000⟩,87,41161866053,8441521⟩, ⟨⟨1459,1550,550987/5000000,171541/2500000⟩,87,41161866053,8660967⟩, ⟨⟨1551,1647,1111223/10000000,697731/10000000⟩,87,41161866053,9399668⟩, ⟨⟨1648,1750,1120399/10000000,354651/5000000⟩,87,41161866053,7642788⟩,
  ⟨⟨1751,1860,1129569/10000000,2253/31250⟩,86,41103376581,6124661⟩, ⟨⟨1861,1977,35587/312500,732771/10000000⟩,86,41103376581,7876518⟩, ⟨⟨1978,2101,1148007/10000000,46543/625000⟩,86,41103376581,9330293⟩, ⟨⟨2102,2233,289301/2500000,189167/2500000⟩,86,41103376581,6482880⟩,
  ⟨⟨2234,2373,72901/625000,768763/10000000⟩,86,41103376581,8699216⟩, ⟨⟨2374,2522,1175609/10000000,780929/10000000⟩,86,41103376581,7399808⟩, ⟨⟨2523,2680,1184817/10000000,79321/1000000⟩,86,41103376581,7297359⟩, ⟨⟨2681,2848,298501/2500000,402779/5000000⟩,86,41103376581,9079288⟩,
  ⟨⟨2849,3027,1203197/10000000,818011/10000000⟩,86,41103376581,7150676⟩, ⟨⟨3028,3217,606207/5000000,830591/10000000⟩,86,41103376581,6716808⟩, ⟨⟨3218,3419,1221619/10000000,843251/10000000⟩,86,41103376581,7530607⟩, ⟨⟨3420,3633,307707/2500000,856013/10000000⟩,85,41037597076,7923847⟩,
  ⟨⟨3634,3861,155001/1250000,868829/10000000⟩,85,41037597076,7207710⟩, ⟨⟨3862,4103,312303/2500000,35271/400000⟩,85,41037597076,7535294⟩, ⟨⟨4104,4360,251681/2000000,894801/10000000⟩,85,41037597076,7090181⟩, ⟨⟨4361,4633,158449/1250000,453957/5000000⟩,85,41037597076,6456456⟩,
  ⟨⟨4634,4923,159597/1250000,921117/10000000⟩,85,41037597076,6932310⟩, ⟨⟨4924,5231,1285957/10000000,233603/2500000⟩,85,41037597076,7507207⟩, ⟨⟨5232,5558,259027/2000000,473899/5000000⟩,85,41037597076,7034912⟩, ⟨⟨5559,5906,81519/625000,192253/2000000⟩,85,41037597076,7663692⟩,
  ⟨⟨5907,6276,1313489/10000000,974851/10000000⟩,85,41037597076,6383141⟩, ⟨⟨6277,6669,661339/5000000,988539/10000000⟩,85,41037597076,6659002⟩, ⟨⟨6670,7086,1331863/10000000,250579/2500000⟩,84,40963609368,7276307⟩, ⟨⟨7087,7529,335259/2500000,101617/1000000⟩,84,40963609368,6151485⟩,
  ⟨⟨7530,8000,1350207/10000000,257529/2500000⟩,84,40963609368,6845749⟩, ⟨⟨8001,8501,169923/1250000,1044167/10000000⟩,84,40963609368,6431806⟩, ⟨⟨8502,9033,136857/1000000,529163/5000000⟩,84,40963609368,7075653⟩, ⟨⟨9034,9598,1377751/10000000,1072573/10000000⟩,84,40963609368,6660652⟩,
  ⟨⟨9599,10198,693463/5000000,543453/5000000⟩,84,40963609368,6875596⟩, ⟨⟨10199,10836,1396097/10000000,68833/625000⟩,84,40963609368,6093279⟩, ⟨⟨10837,11514,56211/400000,69741/625000⟩,84,40963609368,6447698⟩, ⟨⟨11515,12234,707227/5000000,1130481/10000000⟩,84,40963609368,6144689⟩,
  ⟨⟨12235,12999,1423627/10000000,1145191/10000000⟩,84,40963609368,6823885⟩, ⟨⟨13000,13812,1432801/10000000,579999/5000000⟩,84,40963609368,6415597⟩, ⟨⟨13813,14676,180247/1250000,587451/5000000⟩,83,40880370107,5964046⟩, ⟨⟨14677,15594,1451153/10000000,74369/625000⟩,83,40880370107,6612315⟩,
  ⟨⟨15595,16569,146033/1000000,602501/5000000⟩,83,40880370107,6227285⟩, ⟨⟨16570,17605,734751/5000000,610093/5000000⟩,83,40880370107,6198442⟩, ⟨⟨17606,18706,59147/400000,1235467/10000000⟩,83,40880370107,6117740⟩, ⟨⟨18707,19876,29757/200000,625423/5000000⟩,83,40880370107,5851391⟩,
  ⟨⟨19877,21119,748513/5000000,633161/5000000⟩,83,40880370107,6104226⟩, ⟨⟨21120,22439,1506201/10000000,320473/2500000⟩,83,40880370107,6250260⟩, ⟨⟨22440,23842,1515371/10000000,324387/2500000⟩,83,40880370107,6180610⟩, ⟨⟨23843,25333,23821/156250,262661/2000000⟩,83,40880370107,5741168⟩,
  ⟨⟨25334,26917,1533719/10000000,33229/250000⟩,83,40880370107,6086417⟩, ⟨⟨26918,28600,385723/2500000,672553/5000000⟩,82,40786694407,5762349⟩, ⟨⟨28601,30388,310413/2000000,135789/1000000⟩,82,40786694407,5772811⟩, ⟨⟨30389,32288,1561237/10000000,683531/5000000⟩,82,40786694407,5716386⟩,
  ⟨⟨32289,34307,157041/1000000,275247/2000000⟩,82,40786694407,6164221⟩, ⟨⟨34308,36452,24681/156250,1385409/10000000⟩,82,40786694407,5574191⟩, ⟨⟨36453,38731,1588757/10000000,697291/5000000⟩,82,40786694407,5833645⟩, ⟨⟨38732,41152,159793/1000000,280751/2000000⟩,82,40786694407,5611517⟩,
  ⟨⟨41153,43725,16071/100000,56517/400000⟩,82,40786694407,5874708⟩, ⟨⟨43726,46458,1616273/10000000,711049/5000000⟩,82,40786694407,5480847⟩, ⟨⟨46459,49362,406361/2500000,1431269/10000000⟩,82,40786694407,5594820⟩, ⟨⟨49363,52448,817307/5000000,1440439/10000000⟩,82,40786694407,5622968⟩,
  ⟨⟨52449,55727,1643787/10000000,362403/2500000⟩,82,40786694407,5548835⟩, ⟨⟨55728,59210,1652959/10000000,45587/312500⟩,81,40681221033,5762217⟩, ⟨⟨59211,62911,1662129/10000000,733977/5000000⟩,81,40681221033,5292861⟩, ⟨⟨62912,66843,1671299/10000000,369281/2500000⟩,81,40681221033,5398212⟩,
  ⟨⟨66844,71021,1680469/10000000,743147/5000000⟩,81,40681221033,5428012⟩, ⟨⟨71022,75460,42241/250000,299093/2000000⟩,81,40681221033,5464445⟩, ⟨⟨75461,80177,169881/1000000,300927/2000000⟩,81,40681221033,5359944⟩, ⟨⟨80178,85189,1707981/10000000,756903/5000000⟩,81,40681221033,5350363⟩,
  ⟨⟨85190,90514,53661/312500,1522977/10000000⟩,81,40681221033,5338338⟩, ⟨⟨90515,96172,1726323/10000000,383037/2500000⟩,81,40681221033,5378199⟩, ⟨⟨96173,102183,867747/5000000,1541319/10000000⟩,81,40681221033,5251786⟩, ⟨⟨102184,108570,218083/1250000,1550489/10000000⟩,81,40681221033,5134336⟩,
  ⟨⟨108571,115356,350767/2000000,77983/500000⟩,80,40562921117,5164286⟩, ⟨⟨115357,122566,352601/2000000,156883/1000000⟩,80,40562921117,5253404⟩, ⟨⟨122567,130227,70887/400000,789/5000⟩,80,40562921117,5142999⟩, ⟨⟨130228,138367,890673/5000000,1587171/10000000⟩,80,40562921117,5153245⟩,
  ⟨⟨138368,147015,447629/2500000,1596341/10000000⟩,80,40562921117,5055145⟩, ⟨⟨147016,156204,899843/5000000,1605511/10000000⟩,80,40562921117,5147221⟩, ⟨⟨156205,165967,226107/1250000,1614681/10000000⟩,80,40562921117,4967828⟩, ⟨⟨165968,176340,909013/5000000,1623851/10000000⟩,80,40562921117,4978297⟩,
  ⟨⟨176341,187362,456799/2500000,1633021/10000000⟩,80,40562921117,5092860⟩, ⟨⟨187363,199073,1836367/10000000,102637/625000⟩,80,40562921117,4979105⟩, ⟨⟨199074,211516,1845537/10000000,825681/5000000⟩,80,40562921117,4986005⟩, ⟨⟨211517,224736,1854707/10000000,415133/2500000⟩,79,40430181681,4872505⟩,
  ⟨⟨224737,238783,1863877/10000000,834851/5000000⟩,79,40430181681,4856905⟩, ⟨⟨238784,253707,234131/1250000,1678873/10000000⟩,79,40430181681,4915449⟩, ⟨⟨253708,269564,941109/5000000,1688043/10000000⟩,79,40430181681,4884028⟩, ⟨⟨269565,286412,472847/2500000,1697213/10000000⟩,79,40430181681,4792663⟩,
  ⟨⟨286413,304313,950279/5000000,1706383/10000000⟩,79,40430181681,4750110⟩, ⟨⟨304314,323333,59679/312500,1715553/10000000⟩,79,40430181681,4850596⟩, ⟨⟨323334,343542,959449/5000000,1724723/10000000⟩,79,40430181681,4779502⟩, ⟨⟨343543,365014,482017/2500000,1733893/10000000⟩,79,40430181681,4743722⟩,
  ⟨⟨365015,387828,968619/5000000,1743063/10000000⟩,79,40430181681,4662916⟩, ⟨⟨387829,412068,243301/1250000,1752233/10000000⟩,79,40430181681,4701910⟩, ⟨⟨412069,437823,977789/5000000,1761403/10000000⟩,79,40430181681,4713033⟩, ⟨⟨437824,465187,491187/2500000,1770573/10000000⟩,78,40282125257,4609396⟩,
  ⟨⟨465188,494262,986959/5000000,1779743/10000000⟩,78,40282125257,4642944⟩, ⟨⟨494263,525154,123943/625000,1788913/10000000⟩,78,40282125257,4636557⟩, ⟨⟨525155,557977,996129/5000000,1798083/10000000⟩,78,40282125257,4558027⟩, ⟨⟨557978,592851,500357/2500000,1807253/10000000⟩,78,40282125257,4583020⟩,
  ⟨⟨592852,629905,1005299/5000000,1816423/10000000⟩,78,40282125257,4543484⟩, ⟨⟨629906,669275,252471/1250000,1825593/10000000⟩,78,40282125257,4493573⟩]

private def bs108 : List PricedBucket := [
  ⟨⟨148,157,188003/2500000,319547/10000000⟩,90,41072658315,19703351⟩, ⟨⟨158,167,761851/10000000,327963/10000000⟩,90,41072658315,12122992⟩, ⟨⟨168,178,385543/5000000,167981/5000000⟩,90,41072658315,5780346⟩, ⟨⟨179,190,780631/10000000,344331/10000000⟩,90,41072658315,11111453⟩,
  ⟨⟨191,202,158079/2000000,352999/10000000⟩,90,41072658315,20518216⟩, ⟨⟨203,215,159913/2000000,361237/10000000⟩,90,41072658315,4739336⟩, ⟨⟨216,229,404453/5000000,369727/10000000⟩,90,41072658315,13256402⟩, ⟨⟨230,244,818357/10000000,378417/10000000⟩,90,41072658315,12625322⟩,
  ⟨⟨245,260,103483/1250000,19363/500000⟩,90,41072658315,7875113⟩, ⟨⟨261,277,104673/1250000,198109/5000000⟩,90,41072658315,14819897⟩, ⟨⟨278,295,5293/62500,50657/1250000⟩,90,41072658315,10505255⟩, ⟨⟨296,314,856321/10000000,414341/10000000⟩,89,41029762204,9667650⟩,
  ⟨⟨315,334,216421/2500000,105863/2500000⟩,89,41029762204,6175722⟩, ⟨⟨335,355,874947/10000000,216281/5000000⟩,89,41029762204,11547393⟩, ⟨⟨356,378,884097/10000000,441657/10000000⟩,89,41029762204,8191275⟩, ⟨⟨379,402,446759/5000000,5639/125000⟩,89,41029762204,12832838⟩,
  ⟨⟨403,428,451379/5000000,230249/5000000⟩,89,41029762204,7206917⟩, ⟨⟨429,455,912167/10000000,470147/10000000⟩,89,41029762204,11392064⟩, ⟨⟨456,484,115169/1250000,479663/10000000⟩,89,41029762204,10746216⟩, ⟨⟨485,515,93063/1000000,122343/2500000⟩,89,41029762204,10046762⟩,
  ⟨⟨516,548,469977/5000000,124807/2500000⟩,89,41029762204,7508011⟩, ⟨⟨549,583,949283/10000000,254593/5000000⟩,89,41029762204,8813414⟩, ⟨⟨584,620,958583/10000000,129803/2500000⟩,88,40981539720,13238279⟩, ⟨⟨621,659,241957/2500000,21171/400000⟩,88,40981539720,9294495⟩,
  ⟨⟨660,701,488497/5000000,134837/2500000⟩,88,40981539720,8813686⟩, ⟨⟨702,745,493139/5000000,549647/10000000⟩,88,40981539720,8240102⟩, ⟨⟨746,792,497713/5000000,559891/10000000⟩,88,40981539720,7831319⟩, ⟨⟨793,842,1004621/10000000,285141/5000000⟩,88,40981539720,9764291⟩,
  ⟨⟨843,895,506911/5000000,72597/1250000⟩,88,40981539720,9197305⟩, ⟨⟨896,951,511499/5000000,591337/10000000⟩,88,40981539720,7550694⟩, ⟨⟨952,1011,1032121/10000000,601931/10000000⟩,88,40981539720,8157313⟩, ⟨⟨1012,1075,520659/5000000,306353/5000000⟩,88,40981539720,10571855⟩,
  ⟨⟨1076,1143,525273/5000000,311807/5000000⟩,88,40981539720,8142839⟩, ⟨⟨1144,1215,132471/1250000,63461/1000000⟩,87,40927340736,7634388⟩, ⟨⟨1216,1291,1068953/10000000,322829/5000000⟩,87,40927340736,9563453⟩, ⟨⟨1292,1372,1078077/10000000,656727/10000000⟩,87,40927340736,6807230⟩,
  ⟨⟨1373,1458,1087227/10000000,333961/5000000⟩,87,40927340736,8441521⟩, ⟨⟨1459,1550,109637/1000000,679203/10000000⟩,87,40927340736,8660967⟩, ⟨⟨1551,1647,276393/2500000,172663/2500000⟩,87,40927340736,9399668⟩, ⟨⟨1648,1750,1114701/10000000,140421/2000000⟩,87,40927340736,7642788⟩,
  ⟨⟨1751,1860,70239/625000,142729/2000000⟩,87,40927340736,6124661⟩, ⟨⟨1861,1977,1132993/10000000,725337/10000000⟩,87,40927340736,7876518⟩, ⟨⟨1978,2101,142771/1250000,184283/2500000⟩,87,40927340736,9330293⟩, ⟨⟨2102,2233,575659/5000000,74899/1000000⟩,87,40927340736,6482880⟩,
  ⟨⟨2234,2373,1160483/10000000,380481/5000000⟩,87,40927340736,8699216⟩, ⟨⟨2374,2522,116963/1000000,154601/2000000⟩,86,40866425549,7399808⟩, ⟨⟨2523,2680,1178791/10000000,392581/5000000⟩,86,40866425549,7297359⟩, ⟨⟨2681,2848,296983/2500000,398693/5000000⟩,86,40866425549,9079288⟩,
  ⟨⟨2849,3027,598539/5000000,50607/625000⟩,86,40866425549,7150676⟩, ⟨⟨3028,3217,150781/1250000,205541/2500000⟩,86,40866425549,6716808⟩, ⟨⟨3218,3419,607703/5000000,104337/1250000⟩,86,40866425549,7530607⟩, ⟨⟨3420,3633,153071/1250000,26479/312500⟩,86,40866425549,7923847⟩,
  ⟨⟨3634,3861,1233701/10000000,430007/5000000⟩,86,40866425549,7207710⟩, ⟨⟨3862,4103,621429/5000000,218207/2500000⟩,86,40866425549,7535294⟩, ⟨⟨4104,4360,250401/2000000,442861/5000000⟩,86,40866425549,7090181⟩, ⟨⟨4361,4633,252229/2000000,449351/5000000⟩,86,40866425549,6456456⟩,
  ⟨⟨4634,4923,635141/5000000,911771/10000000⟩,85,40797956088,6932310⟩, ⟨⟨4924,5231,1279417/10000000,231233/2500000⟩,85,40797956088,7507207⟩, ⟨⟨5232,5558,1288547/10000000,46909/500000⟩,85,40797956088,7034912⟩, ⟨⟨5559,5906,1297671/10000000,951513/10000000⟩,85,40797956088,7663692⟩,
  ⟨⟨5907,6276,163351/1250000,6031/62500⟩,85,40797956088,6383141⟩, ⟨⟨6277,6669,1315951/10000000,978509/10000000⟩,85,40797956088,6659002⟩, ⟨⟨6670,7086,132509/1000000,248037/2500000⟩,85,40797956088,7276307⟩, ⟨⟨7087,7529,266843/2000000,1005859/10000000⟩,85,40797956088,6151485⟩,
  ⟨⟨7530,8000,67167/500000,203933/2000000⟩,85,40797956088,6845749⟩, ⟨⟨8001,8501,135247/1000000,258393/2500000⟩,85,40797956088,6431806⟩, ⟨⟨8502,9033,136161/1000000,1047589/10000000⟩,85,40797956088,7075653⟩, ⟨⟨9034,9598,171343/1250000,1061691/10000000⟩,84,40720983607,6660652⟩,
  ⟨⟨9599,10198,1379873/10000000,26897/250000⟩,84,40720983607,6875596⟩, ⟨⟨10199,10836,1388997/10000000,218031/2000000⟩,84,40720983607,6093279⟩, ⟨⟨10837,11514,87383/625000,220907/2000000⟩,84,40720983607,6447698⟩, ⟨⟨11515,12234,70363/500000,1119011/10000000⟩,84,40720983607,6144689⟩,
  ⟨⟨12235,12999,1416387/10000000,1133573/10000000⟩,84,40720983607,6823885⟩, ⟨⟨13000,13812,712757/5000000,1148229/10000000⟩,84,40720983607,6415597⟩, ⟨⟨13813,14676,717321/5000000,1162981/10000000⟩,84,40720983607,5964046⟩, ⟨⟨14677,15594,1443773/10000000,147229/1250000⟩,84,40720983607,6612315⟩,
  ⟨⟨15595,16569,726451/5000000,596387/5000000⟩,84,40720983607,6227285⟩, ⟨⟨16570,17605,365507/2500000,241561/2000000⟩,84,40720983607,6198442⟩, ⟨⟨17606,18706,294231/2000000,305733/2500000⟩,84,40720983607,6117740⟩, ⟨⟨18707,19876,1480283/10000000,247631/2000000⟩,83,40634429155,5851391⟩,
  ⟨⟨19877,21119,372353/2500000,626737/5000000⟩,83,40634429155,6104226⟩, ⟨⟨21120,22439,1498541/10000000,1268887/10000000⟩,83,40634429155,6250260⟩, ⟨⟨22440,23842,94229/625000,40137/312500⟩,83,40634429155,6180610⟩, ⟨⟨23843,25333,151679/1000000,64999/500000⟩,83,40634429155,5741168⟩,
  ⟨⟨25334,26917,762959/5000000,1315673/10000000⟩,83,40634429155,6086417⟩, ⟨⟨26918,28600,307009/2000000,1331459/10000000⟩,83,40634429155,5762349⟩, ⟨⟨28601,30388,1544171/10000000,1347337/10000000⟩,83,40634429155,5772811⟩, ⟨⟨30389,32288,1553297/10000000,679561/5000000⟩,83,40634429155,5716386⟩,
  ⟨⟨32289,34307,1562423/10000000,171031/1250000⟩,83,40634429155,6164221⟩, ⟨⟨34308,36452,31431/200000,11019/80000⟩,83,40634429155,5574191⟩, ⟨⟨36453,38731,1580677/10000000,693251/5000000⟩,82,40537065406,5833645⟩, ⟨⟨38732,41152,794901/5000000,1395627/10000000⟩,82,40537065406,5611517⟩,
  ⟨⟨41153,43725,1598927/10000000,87797/625000⟩,82,40537065406,5874708⟩, ⟨⟨43726,46458,1608053/10000000,706939/5000000⟩,82,40537065406,5480847⟩, ⟨⟨46459,49362,1617177/10000000,711501/5000000⟩,82,40537065406,5594820⟩, ⟨⟨49363,52448,1626301/10000000,716063/5000000⟩,82,40537065406,5622968⟩,
  ⟨⟨52449,55727,817713/5000000,1441251/10000000⟩,82,40537065406,5548835⟩, ⟨⟨55728,59210,205569/1250000,1450377/10000000⟩,82,40537065406,5762217⟩, ⟨⟨59211,62911,66147/400000,2919/20000⟩,82,40537065406,5292861⟩, ⟨⟨62912,66843,1662799/10000000,91789/625000⟩,82,40537065406,5398212⟩,
  ⟨⟨66844,71021,835961/5000000,1477747/10000000⟩,82,40537065406,5428012⟩, ⟨⟨71022,75460,840523/5000000,1486871/10000000⟩,82,40537065406,5464445⟩, ⟨⟨75461,80177,169017/1000000,299199/2000000⟩,81,40427496080,5359944⟩, ⟨⟨80178,85189,849647/5000000,1505119/10000000⟩,81,40427496080,5350363⟩,
  ⟨⟨85190,90514,1708419/10000000,378561/2500000⟩,81,40427496080,5338338⟩, ⟨⟨90515,96172,1717543/10000000,190421/1250000⟩,81,40427496080,5378199⟩, ⟨⟨96173,102183,1726667/10000000,383123/2500000⟩,81,40427496080,5251786⟩, ⟨⟨102184,108570,1735791/10000000,96351/625000⟩,81,40427496080,5134336⟩,
  ⟨⟨108571,115356,348983/2000000,77537/500000⟩,81,40427496080,5164286⟩, ⟨⟨115357,122566,877019/5000000,1559863/10000000⟩,81,40427496080,5253404⟩, ⟨⟨122567,130227,881581/5000000,1568987/10000000⟩,81,40427496080,5142999⟩, ⟨⟨130228,138367,886143/5000000,1578111/10000000⟩,81,40427496080,5153245⟩,
  ⟨⟨138368,147015,178141/1000000,317447/2000000⟩,81,40427496080,5055145⟩, ⟨⟨147016,156204,1790533/10000000,798179/5000000⟩,80,40304970000,5147221⟩, ⟨⟨156205,165967,1799657/10000000,802741/5000000⟩,80,40304970000,4967828⟩, ⟨⟨165968,176340,90439/500000,322921/2000000⟩,80,40304970000,4978297⟩,
  ⟨⟨176341,187362,1817903/10000000,101483/625000⟩,80,40304970000,5092860⟩, ⟨⟨187363,199073,1827027/10000000,408213/2500000⟩,80,40304970000,4979105⟩, ⟨⟨199074,211516,1836151/10000000,205247/1250000⟩,80,40304970000,4986005⟩, ⟨⟨211517,224736,922637/5000000,1651099/10000000⟩,80,40304970000,4872505⟩,
  ⟨⟨224737,238783,927199/5000000,1660223/10000000⟩,80,40304970000,4856905⟩, ⟨⟨238784,253707,931761/5000000,1669347/10000000⟩,80,40304970000,4915449⟩, ⟨⟨253708,269564,374529/2000000,167847/1000000⟩,80,40304970000,4884028⟩, ⟨⟨269565,286412,235221/1250000,1687593/10000000⟩,80,40304970000,4792663⟩,
  ⟨⟨286413,304313,1890891/10000000,424179/2500000⟩,80,40304970000,4750110⟩, ⟨⟨304314,323333,380003/2000000,21323/125000⟩,79,40167700674,4850596⟩, ⟨⟨323334,343542,954569/5000000,1714963/10000000⟩,79,40167700674,4779502⟩, ⟨⟨343543,365014,959131/5000000,1724087/10000000⟩,79,40167700674,4743722⟩,
  ⟨⟨365015,387828,385477/2000000,173321/1000000⟩,79,40167700674,4662916⟩, ⟨⟨387829,412068,484127/2500000,1742333/10000000⟩,79,40167700674,4701910⟩, ⟨⟨412069,437823,60801/312500,1751457/10000000⟩,79,40167700674,4713033⟩, ⟨⟨437824,465187,390951/2000000,88029/500000⟩,79,40167700674,4609396⟩,
  ⟨⟨465188,494262,981939/5000000,1769703/10000000⟩,79,40167700674,4642944⟩, ⟨⟨494263,525154,986501/5000000,1778827/10000000⟩,79,40167700674,4636557⟩, ⟨⟨525155,557977,15857/80000,35759/200000⟩,79,40167700674,4558027⟩, ⟨⟨557978,592851,1991249/10000000,898537/5000000⟩,79,40167700674,4583020⟩,
  ⟨⟨592852,629905,500093/2500000,1806197/10000000⟩,78,40014943788,4543484⟩, ⟨⟨629906,669275,401899/2000000,45383/250000⟩,78,40014943788,4493573⟩, ⟨⟨669276,711105,2018619/10000000,456111/2500000⟩,78,40014943788,4549097⟩]

private def bs129 : List PricedBucket := [
  ⟨⟨158,167,189911/2500000,163033/5000000⟩,91,40982030020,12122992⟩, ⟨⟨168,178,192213/2500000,334019/10000000⟩,91,40982030020,5780346⟩, ⟨⟨179,190,6081/78125,171169/5000000⟩,91,40982030020,11111453⟩, ⟨⟨191,202,157621/2000000,350957/10000000⟩,91,40982030020,20518216⟩,
  ⟨⟨203,215,12457/156250,359147/10000000⟩,90,40942946360,4739336⟩, ⟨⟨216,229,403281/5000000,367587/10000000⟩,90,40942946360,13256402⟩, ⟨⟨230,244,163197/2000000,376227/10000000⟩,90,40942946360,12625322⟩, ⟨⟨245,260,165093/2000000,385019/10000000⟩,90,40942946360,7875113⟩,
  ⟨⟨261,277,417479/5000000,196963/5000000⟩,90,40942946360,14819897⟩, ⟨⟨278,295,422213/5000000,40291/1000000⟩,90,40942946360,10505255⟩, ⟨⟨296,314,10673/125000,51493/1250000⟩,90,40942946360,9667650⟩, ⟨⟨315,334,34527/400000,421001/10000000⟩,90,40942946360,6175722⟩,
  ⟨⟨335,355,218103/2500000,430059/10000000⟩,90,40942946360,11547393⟩, ⟨⟨356,378,176307/2000000,439101/10000000⟩,90,40942946360,8191275⟩, ⟨⟨379,402,890929/10000000,448509/10000000⟩,90,40942946360,12832838⟩, ⟨⟨403,428,450071/5000000,457833/10000000⟩,89,40899013957,7206917⟩,
  ⟨⟨429,455,909523/10000000,233713/5000000⟩,89,40899013957,11392064⟩, ⟨⟨456,484,459341/5000000,476887/10000000⟩,89,40899013957,10746216⟩, ⟨⟨485,515,927933/10000000,24327/500000⟩,89,40899013957,10046762⟩, ⟨⟨516,548,93723/1000000,248169/5000000⟩,89,40899013957,7508011⟩,
  ⟨⟨549,583,236633/2500000,506239/10000000⟩,89,40899013957,8813414⟩, ⟨⟨584,620,191161/2000000,516207/10000000⟩,89,40899013957,13238279⟩, ⟨⟨621,659,965023/10000000,131553/2500000⟩,89,40899013957,9294495⟩, ⟨⟨660,701,487081/5000000,268113/5000000⟩,89,40899013957,8813686⟩,
  ⟨⟨702,745,49171/500000,273233/5000000⟩,89,40899013957,8240102⟩, ⟨⟨746,792,496271/5000000,556651/10000000⟩,89,40899013957,7831319⟩, ⟨⟨793,842,1001709/10000000,566981/10000000⟩,88,40849645285,9764291⟩, ⟨⟨843,895,252721/2500000,115483/2000000⟩,88,40849645285,9197305⟩,
  ⟨⟨896,951,1020033/10000000,293957/5000000⟩,88,40849645285,7550694⟩, ⟨⟨952,1011,102913/1000000,598447/10000000⟩,88,40849645285,8157313⟩, ⟨⟨1012,1075,1038301/10000000,609161/10000000⟩,88,40849645285,10571855⟩, ⟨⟨1076,1143,523751/5000000,124001/2000000⟩,88,40849645285,8142839⟩,
  ⟨⟨1144,1215,1056697/10000000,315469/5000000⟩,88,40849645285,7634388⟩, ⟨⟨1216,1291,8327/78125,320961/5000000⟩,88,40849645285,9563453⟩, ⟨⟨1292,1372,134369/1250000,26117/400000⟩,88,40849645285,6807230⟩, ⟨⟨1373,1458,1084077/10000000,332029/5000000⟩,88,40849645285,8441521⟩,
  ⟨⟨1459,1550,1093193/10000000,675273/10000000⟩,88,40849645285,8660967⟩, ⟨⟨1551,1647,34449/312500,137331/2000000⟩,88,40849645285,9399668⟩, ⟨⟨1648,1750,111147/1000000,698041/10000000⟩,87,40794177734,7642788⟩, ⟨⟨1751,1860,1120567/10000000,354757/5000000⟩,87,40794177734,6124661⟩,
  ⟨⟨1861,1977,1129709/10000000,360569/5000000⟩,87,40794177734,7876518⟩, ⟨⟨1978,2101,569429/5000000,366433/5000000⟩,87,40794177734,9330293⟩, ⟨⟨2102,2233,573991/5000000,46541/625000⟩,87,40794177734,6482880⟩, ⟨⟨2234,2373,1808/15625,378279/5000000⟩,87,40794177734,8699216⟩,
  ⟨⟨2374,2522,1166241/10000000,192133/2500000⟩,87,40794177734,7399808⟩, ⟨⟨2523,2680,9403/80000,390309/5000000⟩,87,40794177734,7297359⟩, ⟨⟨2681,2848,1184489/10000000,792771/10000000⟩,87,40794177734,9079288⟩, ⟨⟨2849,3027,1193609/10000000,402513/5000000⟩,87,40794177734,7150676⟩,
  ⟨⟨3028,3217,18793/156250,408703/5000000⟩,87,40794177734,6716808⟩, ⟨⟨3218,3419,302971/2500000,165973/2000000⟩,86,40731857142,7530607⟩, ⟨⟨3420,3633,1221019/10000000,842423/10000000⟩,86,40731857142,7923847⟩, ⟨⟨3634,3861,615063/5000000,855037/10000000⟩,86,40731857142,7207710⟩,
  ⟨⟨3862,4103,1239257/10000000,867777/10000000⟩,86,40731857142,7535294⟩, ⟨⟨4104,4360,156047/1250000,176119/2000000⟩,86,40731857142,7090181⟩, ⟨⟨4361,4633,125749/1000000,1787/20000⟩,86,40731857142,6456456⟩, ⟨⟨4634,4923,1266601/10000000,181299/2000000⟩,86,40731857142,6932310⟩,
  ⟨⟨4924,5231,127571/1000000,45979/500000⟩,86,40731857142,7507207⟩, ⟨⟨5232,5558,1284813/10000000,3731/40000⟩,86,40731857142,7034912⟩, ⟨⟨5559,5906,129391/1000000,473003/5000000⟩,86,40731857142,7663692⟩, ⟨⟨5907,6276,1303021/10000000,307/3200⟩,86,40731857142,6383141⟩,
  ⟨⟨6277,6669,1312137/10000000,486423/5000000⟩,85,40661829556,6659002⟩, ⟨⟨6670,7086,1057/8000,493203/5000000⟩,85,40661829556,7276307⟩, ⟨⟨7087,7529,1330349/10000000,500019/5000000⟩,85,40661829556,6151485⟩, ⟨⟨7530,8000,1339447/10000000,1013763/10000000⟩,85,40661829556,6845749⟩,
  ⟨⟨8001,8501,1348551/10000000,1027591/10000000⟩,85,40661829556,6431806⟩, ⟨⟨8502,9033,42427/312500,520763/5000000⟩,85,40661829556,7075653⟩, ⟨⟨9034,9598,1366771/10000000,527773/5000000⟩,85,40661829556,6660652⟩, ⟨⟨9599,10198,687937/5000000,1069653/10000000⟩,85,40661829556,6875596⟩,
  ⟨⟨10199,10836,346243/2500000,541923/5000000⟩,85,40661829556,6093279⟩, ⟨⟨10837,11514,348519/2500000,549071/5000000⟩,85,40661829556,6447698⟩, ⟨⟨11515,12234,701591/5000000,222507/2000000⟩,85,40661829556,6144689⟩, ⟨⟨12235,12999,706141/5000000,281753/2500000⟩,85,40661829556,6823885⟩,
  ⟨⟨13000,13812,1421383/10000000,71349/625000⟩,84,40583128539,6415597⟩, ⟨⟨13813,14676,286097/2000000,1156251/10000000⟩,84,40583128539,5964046⟩, ⟨⟨14677,15594,1439589/10000000,234203/2000000⟩,84,40583128539,6612315⟩, ⟨⟨15595,16569,362173/2500000,74117/625000⟩,84,40583128539,6227285⟩,
  ⟨⟨16570,17605,11389/78125,1200817/10000000⟩,84,40583128539,6198442⟩, ⟨⟨17606,18706,366723/2500000,243171/2000000⟩,84,40583128539,6117740⟩, ⟨⟨18707,19876,1475993/10000000,1230989/10000000⟩,84,40583128539,5851391⟩, ⟨⟨19877,21119,185637/1250000,62311/500000⟩,84,40583128539,6104226⟩,
  ⟨⟨21120,22439,747099/5000000,1261543/10000000⟩,84,40583128539,6250260⟩, ⟨⟨22440,23842,300659/2000000,25539/200000⟩,84,40583128539,6180610⟩, ⟨⟨23843,25333,302479/2000000,1292457/10000000⟩,84,40583128539,5741168⟩, ⟨⟨25334,26917,190187/1250000,1308059/10000000⟩,83,40494654553,6086417⟩,
  ⟨⟨26918,28600,382649/2500000,165469/1250000⟩,83,40494654553,5762349⟩, ⟨⟨28601,30388,96231/625000,66977/500000⟩,83,40494654553,5772811⟩, ⟨⟨30389,32288,309759/2000000,67731/500000⟩,83,40494654553,5716386⟩, ⟨⟨32289,34307,311579/2000000,34093/250000⟩,83,40494654553,6164221⟩,
  ⟨⟨34308,36452,391749/2500000,1372821/10000000⟩,83,40494654553,5574191⟩, ⟨⟨36453,38731,49253/312500,1381921/10000000⟩,83,40494654553,5833645⟩, ⟨⟨38732,41152,317039/2000000,69551/500000⟩,83,40494654553,5611517⟩, ⟨⟨41153,43725,1594293/10000000,700059/5000000⟩,83,40494654553,5874708⟩,
  ⟨⟨43726,46458,1603393/10000000,704609/5000000⟩,83,40494654553,5480847⟩, ⟨⟨46459,49362,161249/1000000,283663/2000000⟩,83,40494654553,5594820⟩, ⟨⟨49363,52448,405397/2500000,1427413/10000000⟩,83,40494654553,5622968⟩, ⟨⟨52449,55727,1630687/10000000,44891/312500⟩,82,40395155470,5548835⟩,
  ⟨⟨55728,59210,819893/5000000,1445611/10000000⟩,82,40395155470,5762217⟩, ⟨⟨59211,62911,1648883/10000000,363677/2500000⟩,82,40395155470,5292861⟩, ⟨⟨62912,66843,1657981/10000000,731903/5000000⟩,82,40395155470,5398212⟩, ⟨⟨66844,71021,1667077/10000000,736451/5000000⟩,82,40395155470,5428012⟩,
  ⟨⟨71022,75460,67047/400000,741/5000⟩,82,40395155470,5464445⟩, ⟨⟨75461,80177,210659/1250000,1491097/10000000⟩,82,40395155470,5359944⟩, ⟨⟨80178,85189,169437/1000000,300039/2000000⟩,82,40395155470,5350363⟩, ⟨⟨85190,90514,425867/2500000,1509293/10000000⟩,82,40395155470,5338338⟩,
  ⟨⟨90515,96172,856283/5000000,1518391/10000000⟩,82,40395155470,5378199⟩, ⟨⟨96173,102183,26901/156250,1527489/10000000⟩,82,40395155470,5251786⟩, ⟨⟨102184,108570,1730761/10000000,768293/5000000⟩,81,40283227855,5134336⟩, ⟨⟨108571,115356,869929/5000000,1545683/10000000⟩,81,40283227855,5164286⟩,
  ⟨⟨115357,122566,349791/2000000,77739/500000⟩,81,40283227855,5253404⟩, ⟨⟨122567,130227,439513/2500000,1563877/10000000⟩,81,40283227855,5142999⟩, ⟨⟨130228,138367,35343/200000,62919/400000⟩,81,40283227855,5153245⟩, ⟨⟨138368,147015,1776247/10000000,197759/1250000⟩,81,40283227855,5055145⟩,
  ⟨⟨147016,156204,13948/78125,1591169/10000000⟩,81,40283227855,5147221⟩, ⟨⟨156205,165967,1794441/10000000,800133/5000000⟩,81,40283227855,4967828⟩, ⟨⟨165968,176340,901769/5000000,1609363/10000000⟩,81,40283227855,4978297⟩, ⟨⟨176341,187362,362527/2000000,80923/500000⟩,81,40283227855,5092860⟩,
  ⟨⟨187363,199073,455433/2500000,1627557/10000000⟩,81,40283227855,4979105⟩, ⟨⟨199074,211516,183083/1000000,327331/2000000⟩,81,40283227855,4986005⟩, ⟨⟨211517,224736,1839927/10000000,205719/1250000⟩,80,40158298775,4872505⟩, ⟨⟨224737,238783,28891/156250,1654849/10000000⟩,80,40158298775,4856905⟩,
  ⟨⟨238784,253707,1858121/10000000,831973/5000000⟩,80,40158298775,4915449⟩, ⟨⟨253708,269564,933609/5000000,1673043/10000000⟩,80,40158298775,4884028⟩, ⟨⟨269565,286412,375263/2000000,84107/500000⟩,80,40158298775,4792663⟩, ⟨⟨286413,304313,471353/2500000,1691237/10000000⟩,80,40158298775,4750110⟩,
  ⟨⟨304314,323333,1894509/10000000,850167/5000000⟩,80,40158298775,4850596⟩, ⟨⟨323334,343542,951803/5000000,1709431/10000000⟩,80,40158298775,4779502⟩, ⟨⟨343543,365014,1912703/10000000,13426/78125⟩,80,40158298775,4743722⟩, ⟨⟨365015,387828,9609/50000,13821/80000⟩,80,40158298775,4662916⟩,
  ⟨⟨387829,412068,1930897/10000000,868361/5000000⟩,80,40158298775,4701910⟩, ⟨⟨412069,437823,969997/5000000,1745819/10000000⟩,79,40018453751,4713033⟩, ⟨⟨437824,465187,1949091/10000000,438729/2500000⟩,79,40018453751,4609396⟩, ⟨⟨465188,494262,1958187/10000000,441003/2500000⟩,79,40018453751,4642944⟩,
  ⟨⟨494263,525154,491821/2500000,1773109/10000000⟩,79,40018453751,4636557⟩, ⟨⟨525155,557977,1976381/10000000,891103/5000000⟩,79,40018453751,4558027⟩, ⟨⟨557978,592851,992739/5000000,1791303/10000000⟩,79,40018453751,4583020⟩, ⟨⟨592852,629905,79783/400000,4501/25000⟩,79,40018453751,4543484⟩,
  ⟨⟨629906,669275,250459/1250000,1809497/10000000⟩,79,40018453751,4493573⟩, ⟨⟨669276,711105,2012769/10000000,909297/5000000⟩,79,40018453751,4549097⟩, ⟨⟨711106,755550,1010933/5000000,1827691/10000000⟩,79,40018453751,4453301⟩]

private def bs141 : List PricedBucket := [
  ⟨⟨158,167,758727/10000000,325279/10000000⟩,91,40928826025,12122992⟩, ⟨⟨168,178,30717/400000,166607/5000000⟩,91,40928826025,5780346⟩, ⟨⟨179,190,77743/1000000,341513/10000000⟩,91,40928826025,11111453⟩, ⟨⟨191,202,393577/5000000,35011/1000000⟩,91,40928826025,20518216⟩,
  ⟨⟨203,215,398143/5000000,358281/10000000⟩,91,40928826025,4739336⟩, ⟨⟨216,229,805589/10000000,366701/10000000⟩,91,40928826025,13256402⟩, ⟨⟨230,244,815001/10000000,9383/250000⟩,91,40928826025,12625322⟩, ⟨⟨245,260,82447/1000000,96023/2500000⟩,90,40889350820,7875113⟩,
  ⟨⟨261,277,833951/10000000,24561/625000⟩,90,40889350820,14819897⟩, ⟨⟨278,295,52713/625000,401939/10000000⟩,90,40889350820,10505255⟩, ⟨⟨296,314,85281/1000000,410951/10000000⟩,90,40889350820,9667650⟩, ⟨⟨315,334,431067/5000000,209993/5000000⟩,90,40889350820,6175722⟩,
  ⟨⟨335,355,2723/31250,429023/10000000⟩,90,40889350820,11547393⟩, ⟨⟨356,378,110059/1250000,438043/10000000⟩,90,40889350820,8191275⟩, ⟨⟨379,402,444927/5000000,111857/2500000⟩,90,40889350820,12832838⟩, ⟨⟨403,428,899057/10000000,45673/1000000⟩,90,40889350820,7206917⟩,
  ⟨⟨429,455,454213/5000000,466299/10000000⟩,90,40889350820,11392064⟩, ⟨⟨456,484,458787/5000000,237869/5000000⟩,90,40889350820,10746216⟩, ⟨⟨485,515,463407/5000000,485367/10000000⟩,89,40844985531,10046762⟩, ⟨⟨516,548,9361/100000,247571/5000000⟩,89,40844985531,7508011⟩,
  ⟨⟨549,583,94539/1000000,505019/10000000⟩,89,40844985531,8813414⟩, ⟨⟨584,620,954653/10000000,514963/10000000⟩,89,40844985531,13238279⟩, ⟨⟨621,659,963859/10000000,524943/10000000⟩,89,40844985531,9294495⟩, ⟨⟨660,701,243247/2500000,267467/5000000⟩,89,40844985531,8813686⟩,
  ⟨⟨702,745,491117/5000000,545149/10000000⟩,89,40844985531,8240102⟩, ⟨⟨746,792,198269/2000000,555309/10000000⟩,89,40844985531,7831319⟩, ⟨⟨793,842,1000501/10000000,282807/5000000⟩,89,40844985531,9764291⟩, ⟨⟨843,895,201933/2000000,576023/10000000⟩,89,40844985531,9197305⟩,
  ⟨⟨896,951,1018803/10000000,586497/10000000⟩,89,40844985531,7550694⟩, ⟨⟨952,1011,1027889/10000000,119401/2000000⟩,88,40795138124,8157313⟩, ⟨⟨1012,1075,1037049/10000000,607693/10000000⟩,88,40795138124,10571855⟩, ⟨⟨1076,1143,1046239/10000000,618511/10000000⟩,88,40795138124,8142839⟩,
  ⟨⟨1144,1215,1055423/10000000,629417/10000000⟩,88,40795138124,7634388⟩, ⟨⟨1216,1291,106457/1000000,320187/5000000⟩,88,40795138124,9563453⟩, ⟨⟨1292,1372,134207/1250000,81419/1250000⟩,88,40795138124,6807230⟩, ⟨⟨1373,1458,1082769/10000000,82807/1250000⟩,88,40795138124,8441521⟩,
  ⟨⟨1459,1550,545937/5000000,168411/2500000⟩,88,40795138124,8660967⟩, ⟨⟨1551,1647,1101039/10000000,137/2000⟩,88,40795138124,9399668⟩, ⟨⟨1648,1750,111013/1000000,696359/10000000⟩,88,40795138124,7642788⟩, ⟨⟨1751,1860,69951/625000,176951/2500000⟩,88,40795138124,6124661⟩,
  ⟨⟨1861,1977,1128347/10000000,719401/10000000⟩,88,40795138124,7876518⟩, ⟨⟨1978,2101,227497/2000000,7311/100000⟩,87,40739140793,9330293⟩, ⟨⟨2102,2233,1146597/10000000,37143/500000⟩,87,40739140793,6482880⟩, ⟨⟨2234,2373,46229/400000,150947/2000000⟩,87,40739140793,8699216⟩,
  ⟨⟨2374,2522,582417/5000000,766679/10000000⟩,87,40739140793,7399808⟩, ⟨⟨2523,2680,1173957/10000000,155747/2000000⟩,87,40739140793,7297359⟩, ⟨⟨2681,2848,1183061/10000000,39543/500000⟩,87,40739140793,9079288⟩, ⟨⟨2849,3027,1192169/10000000,200771/2500000⟩,87,40739140793,7150676⟩,
  ⟨⟨3028,3217,600651/5000000,203859/2500000⟩,87,40739140793,6716808⟩, ⟨⟨3218,3419,605211/5000000,103483/1250000⟩,87,40739140793,7530607⟩, ⟨⟨3420,3633,609773/5000000,105049/1250000⟩,87,40739140793,7923847⟩, ⟨⟨3634,3861,1228643/10000000,53311/625000⟩,87,40739140793,7207710⟩,
  ⟨⟨3862,4103,618881/5000000,173137/2000000⟩,86,40676233353,7535294⟩, ⟨⟨4104,4360,1246871/10000000,878473/10000000⟩,86,40676233353,7090181⟩, ⟨⟨4361,4633,627987/5000000,891347/10000000⟩,86,40676233353,6456456⟩, ⟨⟨4634,4923,632537/5000000,90431/1000000⟩,86,40676233353,6932310⟩,
  ⟨⟨4924,5231,1274171/10000000,458681/5000000⟩,86,40676233353,7507207⟩, ⟨⟨5232,5558,20051/156250,930503/10000000⟩,86,40676233353,7034912⟩, ⟨⟨5559,5906,25847/200000,471863/5000000⟩,86,40676233353,7663692⟩, ⟨⟨5907,6276,26029/200000,957063/10000000⟩,86,40676233353,6383141⟩,
  ⟨⟨6277,6669,262111/2000000,970501/10000000⟩,86,40676233353,6659002⟩, ⟨⟨6670,7086,164957/1250000,984027/10000000⟩,86,40676233353,7276307⟩, ⟨⟨7087,7529,265749/2000000,249407/2500000⟩,86,40676233353,6151485⟩, ⟨⟨7530,8000,167229/1250000,25283/250000⟩,86,40676233353,6845749⟩,
  ⟨⟨8001,8501,53877/400000,512557/5000000⟩,85,40605555222,6431806⟩, ⟨⟨8502,9033,1356027/10000000,129877/1250000⟩,85,40605555222,7075653⟩, ⟨⟨9034,9598,1365123/10000000,526501/5000000⟩,85,40605555222,6660652⟩, ⟨⟨9599,10198,274843/2000000,42683/400000⟩,85,40605555222,6875596⟩,
  ⟨⟨10199,10836,1383301/10000000,67577/625000⟩,85,40605555222,6093279⟩, ⟨⟨10837,11514,278479/2000000,219099/2000000⟩,85,40605555222,6447698⟩, ⟨⟨11515,12234,140149/1000000,1109853/10000000⟩,85,40605555222,6144689⟩, ⟨⟨12235,12999,1410579/10000000,224859/2000000⟩,85,40605555222,6823885⟩,
  ⟨⟨13000,13812,1419669/10000000,71177/625000⟩,85,40605555222,6415597⟩, ⟨⟨13813,14676,35719/250000,144183/1250000⟩,85,40605555222,5964046⟩, ⟨⟨14677,15594,1437853/10000000,1168193/10000000⟩,85,40605555222,6612315⟩, ⟨⟨15595,16569,289389/2000000,1183013/10000000⟩,84,40526132596,6227285⟩,
  ⟨⟨16570,17605,728017/5000000,598961/5000000⟩,84,40526132596,6198442⟩, ⟨⟨17606,18706,1465123/10000000,303231/2500000⟩,84,40526132596,6117740⟩, ⟨⟨18707,19876,1474213/10000000,614011/5000000⟩,84,40526132596,5851391⟩, ⟨⟨19877,21119,296661/2000000,77701/625000⟩,84,40526132596,6104226⟩,
  ⟨⟨21120,22439,373099/2500000,629251/5000000⟩,84,40526132596,6250260⟩, ⟨⟨22440,23842,750741/5000000,79617/625000⟩,84,40526132596,6180610⟩, ⟨⟨23843,25333,1510571/10000000,1289341/10000000⟩,84,40526132596,5741168⟩, ⟨⟨25334,26917,1519661/10000000,260981/2000000⟩,84,40526132596,6086417⟩,
  ⟨⟨26918,28600,1528751/10000000,1320563/10000000⟩,84,40526132596,5762349⟩, ⟨⟨28601,30388,19223/125000,167039/1250000⟩,84,40526132596,5772811⟩, ⟨⟨30389,32288,96683/625000,1352153/10000000⟩,83,40436857333,5716386⟩, ⟨⟨32289,34307,1556017/10000000,680921/5000000⟩,83,40436857333,6164221⟩,
  ⟨⟨34308,36452,782553/5000000,1370931/10000000⟩,83,40436857333,5574191⟩, ⟨⟨36453,38731,314839/2000000,69001/500000⟩,83,40436857333,5833645⟩, ⟨⟨38732,41152,395821/2500000,1389109/10000000⟩,83,40436857333,5611517⟩, ⟨⟨41153,43725,159237/1000000,279639/2000000⟩,83,40436857333,5874708⟩,
  ⟨⟨43726,46458,1601459/10000000,351821/2500000⟩,83,40436857333,5480847⟩, ⟨⟨46459,49362,805273/5000000,1416371/10000000⟩,83,40436857333,5594820⟩, ⟨⟨49363,52448,101227/625000,1425457/10000000⟩,83,40436857333,5622968⟩, ⟨⟨52449,55727,20359/125000,286909/2000000⟩,83,40436857333,5548835⟩,
  ⟨⟨55728,59210,1637809/10000000,721817/5000000⟩,83,40436857333,5762217⟩, ⟨⟨59211,62911,329379/2000000,18159/125000⟩,83,40436857333,5292861⟩, ⟨⟨62912,66843,1655981/10000000,730903/5000000⟩,82,40336466910,5398212⟩, ⟨⟨66844,71021,1665067/10000000,367723/2500000⟩,82,40336466910,5428012⟩,
  ⟨⟨71022,75460,1674153/10000000,739989/5000000⟩,82,40336466910,5464445⟩, ⟨⟨75461,80177,1683239/10000000,186133/1250000⟩,82,40336466910,5359944⟩, ⟨⟨80178,85189,846163/5000000,1498151/10000000⟩,82,40336466910,5350363⟩, ⟨⟨85190,90514,850707/5000000,1507239/10000000⟩,82,40336466910,5338338⟩,
  ⟨⟨90515,96172,3421/20000,60653/400000⟩,82,40336466910,5378199⟩, ⟨⟨96173,102183,429897/2500000,1525413/10000000⟩,82,40336466910,5251786⟩, ⟨⟨102184,108570,864337/5000000,1534499/10000000⟩,82,40336466910,5134336⟩, ⟨⟨108571,115356,10861/62500,308717/2000000⟩,82,40336466910,5164286⟩,
  ⟨⟨115357,122566,873423/5000000,1552671/10000000⟩,82,40336466910,5253404⟩, ⟨⟨122567,130227,438983/2500000,1561757/10000000⟩,81,40223558775,5142999⟩, ⟨⟨130228,138367,1765019/10000000,392711/2500000⟩,81,40223558775,5153245⟩, ⟨⟨138368,147015,354821/2000000,157993/1000000⟩,81,40223558775,5055145⟩,
  ⟨⟨147016,156204,1783191/10000000,198627/1250000⟩,81,40223558775,5147221⟩, ⟨⟨156205,165967,1792277/10000000,799051/5000000⟩,81,40223558775,4967828⟩, ⟨⟨165968,176340,1801363/10000000,401797/2500000⟩,81,40223558775,4978297⟩, ⟨⟨176341,187362,1810449/10000000,808137/5000000⟩,81,40223558775,5092860⟩,
  ⟨⟨187363,199073,363907/2000000,20317/125000⟩,81,40223558775,4979105⟩, ⟨⟨199074,211516,914311/5000000,1634447/10000000⟩,81,40223558775,4986005⟩, ⟨⟨211517,224736,459427/2500000,1643533/10000000⟩,81,40223558775,4872505⟩, ⟨⟨224737,238783,923397/5000000,1652619/10000000⟩,81,40223558775,4856905⟩,
  ⟨⟨238784,253707,1855881/10000000,830853/5000000⟩,81,40223558775,4915449⟩, ⟨⟨253708,269564,932483/5000000,1670791/10000000⟩,80,40097635819,4884028⟩, ⟨⟨269565,286412,468513/2500000,1679877/10000000⟩,80,40097635819,4792663⟩, ⟨⟨286413,304313,941569/5000000,1688963/10000000⟩,80,40097635819,4750110⟩,
  ⟨⟨304314,323333,14783/78125,1698049/10000000⟩,80,40097635819,4850596⟩, ⟨⟨323334,343542,190131/1000000,341427/2000000⟩,80,40097635819,4779502⟩, ⟨⟨343543,365014,477599/2500000,1716221/10000000⟩,80,40097635819,4743722⟩, ⟨⟨365015,387828,959741/5000000,1725307/10000000⟩,80,40097635819,4662916⟩,
  ⟨⟨387829,412068,241071/1250000,1734393/10000000⟩,80,40097635819,4701910⟩, ⟨⟨412069,437823,968827/5000000,1743479/10000000⟩,80,40097635819,4713033⟩, ⟨⟨437824,465187,97337/500000,350513/2000000⟩,80,40097635819,4609396⟩, ⟨⟨465188,494262,977913/5000000,1761651/10000000⟩,80,40097635819,4642944⟩,
  ⟨⟨494263,525154,122807/625000,1770737/10000000⟩,79,39956725490,4636557⟩, ⟨⟨525155,557977,986999/5000000,1779823/10000000⟩,79,39956725490,4558027⟩, ⟨⟨557978,592851,495771/2500000,1788909/10000000⟩,79,39956725490,4583020⟩, ⟨⟨592852,629905,199217/1000000,359599/2000000⟩,79,39956725490,4543484⟩,
  ⟨⟨629906,669275,250157/1250000,1807081/10000000⟩,79,39956725490,4493573⟩, ⟨⟨669276,711105,1005171/5000000,1816167/10000000⟩,79,39956725490,4549097⟩, ⟨⟨711106,755550,2019427/10000000,456313/2500000⟩,79,39956725490,4453301⟩]

private def bs146 : List PricedBucket := [
  ⟨⟨158,167,378087/5000000,161547/5000000⟩,91,40780163136,12122992⟩, ⟨⟨168,178,38267/500000,165487/5000000⟩,91,40780163136,5780346⟩, ⟨⟨179,190,774813/10000000,169609/5000000⟩,91,40780163136,11111453⟩, ⟨⟨191,202,156901/2000000,173879/5000000⟩,91,40780163136,20518216⟩,
  ⟨⟨203,215,793607/10000000,177937/5000000⟩,91,40780163136,4739336⟩, ⟨⟨216,229,401439/5000000,364237/10000000⟩,91,40780163136,13256402⟩, ⟨⟨230,244,406129/5000000,186399/5000000⟩,91,40780163136,12625322⟩, ⟨⟨245,260,164339/2000000,38151/1000000⟩,91,40780163136,7875113⟩,
  ⟨⟨261,277,103893/1250000,78067/2000000⟩,90,40739580253,14819897⟩, ⟨⟨278,295,840569/10000000,199619/5000000⟩,90,40739580253,10505255⟩, ⟨⟨296,314,42497/500000,408189/10000000⟩,90,40739580253,9667650⟩, ⟨⟨315,334,859233/10000000,104291/2500000⟩,90,40739580253,6175722⟩,
  ⟨⟨335,355,868427/10000000,21307/500000⟩,90,40739580253,11547393⟩, ⟨⟨356,378,877509/10000000,435099/10000000⟩,90,40739580253,8191275⟩, ⟨⟨379,402,44343/500000,222211/5000000⟩,90,40739580253,12832838⟩, ⟨⟨403,428,896031/10000000,453661/10000000⟩,90,40739580253,7206917⟩,
  ⟨⟨429,455,905369/10000000,231583/5000000⟩,90,40739580253,11392064⟩, ⟨⟨456,484,457243/5000000,472541/10000000⟩,90,40739580253,10746216⟩, ⟨⟨485,515,184739/2000000,241053/5000000⟩,90,40739580253,10046762⟩, ⟨⟨516,548,932949/10000000,245907/5000000⟩,89,40693990619,7508011⟩,
  ⟨⟨549,583,942209/10000000,250813/5000000⟩,89,40693990619,8813414⟩, ⟨⟨584,620,11893/125000,511503/10000000⟩,89,40693990619,13238279⟩, ⟨⟨621,659,120077/1250000,521417/10000000⟩,89,40693990619,9294495⟩, ⟨⟨660,701,969713/10000000,531339/10000000⟩,89,40693990619,8813686⟩,
  ⟨⟨702,745,61183/625000,270743/5000000⟩,89,40693990619,8240102⟩, ⟨⟨746,792,123501/1250000,551577/10000000⟩,89,40693990619,7831319⟩, ⟨⟨793,842,498567/5000000,280907/5000000⟩,89,40693990619,9764291⟩, ⟨⟨843,895,1006267/10000000,572153/10000000⟩,89,40693990619,9197305⟩,
  ⟨⟨896,951,507687/5000000,145639/2500000⟩,89,40693990619,7550694⟩, ⟨⟨952,1011,1024429/10000000,18531/312500⟩,89,40693990619,8157313⟩, ⟨⟨1012,1075,516779/5000000,75451/1250000⟩,89,40693990619,10571855⟩, ⟨⟨1076,1143,521359/5000000,122871/2000000⟩,88,40642789351,8142839⟩,
  ⟨⟨1144,1215,1051871/10000000,156297/2500000⟩,88,40642789351,7634388⟩, ⟨⟨1216,1291,265247/2500000,79509/1250000⟩,88,40642789351,9563453⟩, ⟨⟨1292,1372,1070043/10000000,10109/156250⟩,88,40642789351,6807230⟩, ⟨⟨1373,1458,8633/80000,131601/2000000⟩,88,40642789351,8441521⟩,
  ⟨⟨1459,1550,5441/50000,334559/5000000⟩,88,40642789351,8660967⟩, ⟨⟨1551,1647,1097333/10000000,680397/10000000⟩,88,40642789351,9399668⟩, ⟨⟨1648,1750,553197/5000000,4323/62500⟩,88,40642789351,7642788⟩, ⟨⟨1751,1860,1115449/10000000,87881/1250000⟩,88,40642789351,6124661⟩,
  ⟨⟨1861,1977,22491/200000,714567/10000000⟩,88,40642789351,7876518⟩, ⟨⟨1978,2101,1133657/10000000,181547/2500000⟩,88,40642789351,9330293⟩, ⟨⟨2102,2233,1142739/10000000,73787/1000000⟩,87,40585294029,6482880⟩, ⟨⟨2234,2373,287959/2500000,23427/312500⟩,87,40585294029,8699216⟩,
  ⟨⟨2374,2522,580457/5000000,761527/10000000⟩,87,40585294029,7399808⟩, ⟨⟨2523,2680,1170007/10000000,6043/78125⟩,87,40585294029,7297359⟩, ⟨⟨2681,2848,1179079/10000000,157109/2000000⟩,87,40585294029,9079288⟩, ⟨⟨2849,3027,1188157/10000000,99711/1250000⟩,87,40585294029,7150676⟩,
  ⟨⟨3028,3217,1197259/10000000,809957/10000000⟩,87,40585294029,6716808⟩, ⟨⟨3218,3419,1206349/10000000,411151/5000000⟩,87,40585294029,7530607⟩, ⟨⟨3420,3633,607721/5000000,166949/2000000⟩,87,40585294029,7923847⟩, ⟨⟨3634,3861,306127/2500000,211811/2500000⟩,87,40585294029,7207710⟩,
  ⟨⟨3862,4103,1233597/10000000,859869/10000000⟩,87,40585294029,7535294⟩, ⟨⟨4104,4360,49707/400000,872571/10000000⟩,86,40520727483,7090181⟩, ⟨⟨4361,4633,1251747/10000000,885357/10000000⟩,86,40520727483,6456456⟩, ⟨⟨4634,4923,78801/625000,898233/10000000⟩,86,40520727483,6932310⟩,
  ⟨⟨4924,5231,1269883/10000000,455599/5000000⟩,86,40520727483,7507207⟩, ⟨⟨5232,5558,255789/2000000,3697/40000⟩,86,40520727483,7034912⟩, ⟨⟨5559,5906,1288001/10000000,187477/2000000⟩,86,40520727483,7663692⟩, ⟨⟨5907,6276,129707/1000000,118829/1250000⟩,86,40520727483,6383141⟩,
  ⟨⟨6277,6669,40817/312500,963979/10000000⟩,86,40520727483,6659002⟩, ⟨⟨6670,7086,263043/2000000,195483/2000000⟩,86,40520727483,7276307⟩, ⟨⟨7087,7529,1324273/10000000,39637/400000⟩,86,40520727483,6151485⟩, ⟨⟨7530,8000,1333329/10000000,251131/2500000⟩,86,40520727483,6845749⟩,
  ⟨⟨8001,8501,167799/1250000,509113/5000000⟩,86,40520727483,6431806⟩, ⟨⟨8502,9033,1351463/10000000,516017/5000000⟩,85,40448210389,7075653⟩, ⟨⟨9034,9598,1360529/10000000,522963/5000000⟩,85,40448210389,6660652⟩, ⟨⟨9599,10198,136959/1000000,16561/156250⟩,85,40448210389,6875596⟩,
  ⟨⟨10199,10836,689323/5000000,1073967/10000000⟩,85,40448210389,6093279⟩, ⟨⟨10837,11514,1387709/10000000,544067/5000000⟩,85,40448210389,6447698⟩, ⟨⟨11515,12234,1396773/10000000,220479/2000000⟩,85,40448210389,6144689⟩, ⟨⟨12235,12999,175729/1250000,1116741/10000000⟩,85,40448210389,6823885⟩,
  ⟨⟨13000,13812,1414891/10000000,56559/500000⟩,85,40448210389,6415597⟩, ⟨⟨13813,14676,88997/625000,572857/5000000⟩,85,40448210389,5964046⟩, ⟨⟨14677,15594,716507/5000000,1160343/10000000⟩,85,40448210389,6612315⟩, ⟨⟨15595,16569,360519/2500000,235013/2000000⟩,85,40448210389,6227285⟩,
  ⟨⟨16570,17605,725567/5000000,1189873/10000000⟩,84,40366748176,6198442⟩, ⟨⟨17606,18706,45631/312500,602387/5000000⟩,84,40366748176,6117740⟩, ⟨⟨18707,19876,367313/2500000,1219771/10000000⟩,84,40366748176,5851391⟩, ⟨⟨19877,21119,1478313/10000000,617431/5000000⟩,84,40366748176,6104226⟩,
  ⟨⟨21120,22439,743687/5000000,625023/5000000⟩,84,40366748176,6250260⟩, ⟨⟨22440,23842,1496429/10000000,1265313/10000000⟩,84,40366748176,6180610⟩, ⟨⟨23843,25333,1505487/10000000,1280677/10000000⟩,84,40366748176,5741168⟩, ⟨⟨25334,26917,1514547/10000000,648069/5000000⟩,84,40366748176,6086417⟩,
  ⟨⟨26918,28600,761803/5000000,1311689/10000000⟩,84,40366748176,5762349⟩, ⟨⟨28601,30388,191583/1250000,331833/2500000⟩,84,40366748176,5772811⟩, ⟨⟨30389,32288,770861/5000000,1343067/10000000⟩,84,40366748176,5716386⟩, ⟨⟨32289,34307,77539/500000,271321/2000000⟩,84,40366748176,6164221⟩,
  ⟨⟨34308,36452,1559839/10000000,42677/312500⟩,83,40275208359,5574191⟩, ⟨⟨36453,38731,784449/5000000,1374723/10000000⟩,83,40275208359,5833645⟩, ⟨⟨38732,41152,315591/2000000,69189/500000⟩,83,40275208359,5611517⟩, ⟨⟨41153,43725,396753/2500000,1392837/10000000⟩,83,40275208359,5874708⟩,
  ⟨⟨43726,46458,159607/1000000,280379/2000000⟩,83,40275208359,5480847⟩, ⟨⟨46459,49362,802563/5000000,1410951/10000000⟩,83,40275208359,5594820⟩, ⟨⟨49363,52448,807091/5000000,1420007/10000000⟩,83,40275208359,5622968⟩, ⟨⟨52449,55727,1623239/10000000,178633/1250000⟩,83,40275208359,5548835⟩,
  ⟨⟨55728,59210,1632297/10000000,719061/5000000⟩,83,40275208359,5762217⟩, ⟨⟨59211,62911,205169/1250000,1447177/10000000⟩,83,40275208359,5292861⟩, ⟨⟨62912,66843,206301/1250000,1456233/10000000⟩,83,40275208359,5398212⟩, ⟨⟨66844,71021,1659463/10000000,183161/1250000⟩,82,40172298900,5428012⟩,
  ⟨⟨71022,75460,1668519/10000000,184293/1250000⟩,82,40172298900,5464445⟩, ⟨⟨75461,80177,838787/5000000,1483399/10000000⟩,82,40172298900,5359944⟩, ⟨⟨80178,85189,1686631/10000000,186557/1250000⟩,82,40172298900,5350363⟩, ⟨⟨85190,90514,211961/1250000,1501513/10000000⟩,82,40172298900,5338338⟩,
  ⟨⟨90515,96172,213093/1250000,1510569/10000000⟩,82,40172298900,5378199⟩, ⟨⟨96173,102183,8569/50000,12157/80000⟩,82,40172298900,5251786⟩, ⟨⟨102184,108570,215357/1250000,1528681/10000000⟩,82,40172298900,5134336⟩, ⟨⟨108571,115356,216489/1250000,1537737/10000000⟩,82,40172298900,5164286⟩,
  ⟨⟨115357,122566,1740967/10000000,193349/1250000⟩,82,40172298900,5253404⟩, ⟨⟨122567,130227,1750023/10000000,194481/1250000⟩,82,40172298900,5142999⟩, ⟨⟨130228,138367,1759079/10000000,195613/1250000⟩,82,40172298900,5153245⟩, ⟨⟨138368,147015,353627/2000000,39349/250000⟩,81,40056634534,5055145⟩,
  ⟨⟨147016,156204,177719/1000000,316603/2000000⟩,81,40056634534,5147221⟩, ⟨⟨156205,165967,893123/5000000,1592071/10000000⟩,81,40056634534,4967828⟩, ⟨⟨165968,176340,1795301/10000000,800563/5000000⟩,81,40056634534,4978297⟩, ⟨⟨176341,187362,451089/2500000,1610181/10000000⟩,81,40056634534,5092860⟩,
  ⟨⟨187363,199073,453353/2500000,1619237/10000000⟩,81,40056634534,4979105⟩, ⟨⟨199074,211516,455617/2500000,1628293/10000000⟩,81,40056634534,4986005⟩, ⟨⟨211517,224736,457881/2500000,1637349/10000000⟩,81,40056634534,4872505⟩, ⟨⟨224737,238783,1840579/10000000,411601/2500000⟩,81,40056634534,4856905⟩,
  ⟨⟨238784,253707,369927/2000000,82773/500000⟩,81,40056634534,4915449⟩, ⟨⟨253708,269564,185869/1000000,332903/2000000⟩,81,40056634534,4884028⟩, ⟨⟨269565,286412,373549/2000000,167357/1000000⟩,80,39927931207,4792663⟩, ⟨⟨286413,304313,1876801/10000000,841313/5000000⟩,80,39927931207,4750110⟩,
  ⟨⟨304314,323333,58933/312500,1691681/10000000⟩,80,39927931207,4850596⟩, ⟨⟨323334,343542,1894911/10000000,13287/78125⟩,80,39927931207,4779502⟩, ⟨⟨343543,365014,1903967/10000000,53431/312500⟩,80,39927931207,4743722⟩, ⟨⟨365015,387828,956511/5000000,1718847/10000000⟩,80,39927931207,4662916⟩,
  ⟨⟨387829,412068,961039/5000000,1727903/10000000⟩,80,39927931207,4701910⟩, ⟨⟨412069,437823,1931133/10000000,868479/5000000⟩,80,39927931207,4713033⟩, ⟨⟨437824,465187,1940189/10000000,873007/5000000⟩,80,39927931207,4609396⟩, ⟨⟨465188,494262,487311/2500000,1755069/10000000⟩,80,39927931207,4642944⟩,
  ⟨⟨494263,525154,1958299/10000000,441031/2500000⟩,80,39927931207,4636557⟩, ⟨⟨525155,557977,393471/2000000,88659/500000⟩,79,39784040691,4558027⟩, ⟨⟨557978,592851,197641/1000000,356447/2000000⟩,79,39784040691,4583020⟩, ⟨⟨592852,629905,397093/2000000,179129/1000000⟩,79,39784040691,4543484⟩,
  ⟨⟨629906,669275,1994521/10000000,900173/5000000⟩,79,39784040691,4493573⟩, ⟨⟨669276,711105,250447/1250000,1809401/10000000⟩,79,39784040691,4549097⟩, ⟨⟨711106,755550,2012631/10000000,227307/1250000⟩,79,39784040691,4453301⟩, ⟨⟨755551,802772,2021687/10000000,228439/1250000⟩,79,39784040691,4489033⟩]

def bins : Array Bin := #[
  ⟨⟨125,251/2,532336,1390657200939815313631162847⟩,0x9ed2142c50009e68edb8e0009ed83b48a0009e62b06f70009edf443340009e5b921e40009ee74ede70009e5374dcd0009ef08005a0009e4a378750009efb01d720009e3fb54cf0009f07048cf0009e33c47f70009f14bdbb90009e26368870009f24605fd0009e16d79d40009f36364820009e056d2240009f4a820f40009df1b52680009f6183b1c0009ddb65bad0009f7b91eb50009dc22cc0f0009f9919bbb0009da5addea0009fba70b5d0009d8580bf40009fdff91150009d612ec18000a00a358740009d383446b000a039ad53d0009d09fd1e9000a06ef011d0009cd5df9f7000a0aa9aed80009c9b19e06000a0ed4dab80009c58d2137000a137d114e0009c0e104e3000a18b109370009bb9ba8d5000a1e7d990e0009b5a88e7e000a24f1e01d0009aef074c7000a2c2177730009a75a2274000a341f675d00099ed37c71000a3cff25db00099563bab8000a46da4d6700098ad594b2000a51cb1cb600097f21106d000a5dee1e0a00097253a86d000a6b639c98000964383772000a7a4ee68c0009549f82fe000a8ad78670000943a768d8000a9d30293a00093123881a000ab185ac6a00091cd6258d000ac80ff1f2000906c0b7ec000ae1168eb30008eebcab59000afce53e2a0008d48d23d2000b1bc81b390008b833bbb7000b3e23b85200089963da0a000b64606d00000877c5efb1000b8f06785000085384b05e000bbe97f97300082c4ea4f5000bf3647f2800080182c3de000c2a2dfb8e0007d33554d4000c60c6327f0007a149f2c5000c9b4bd4b700076ae987b3000cd8683d3500073003f6b0000d1543af540006f0507806000d566a41870006aafa9edd000d9af5acf400065fe6828e000ddf453a8e00060e970447000e280cec490005b5646a3a000e759c9968000554e9c656000ec2c42e940004ebcd5ecf000f14a2ce1300047836ccd7000f6cfd87b40003f9fb35d0000fc4d6859300037076ec770010220571f90002d893ca0300108757f040000232430aeb0010ec16620b000179f0fb3600115600461d0000add134380011cb7df1ef0000000000000012407d0c7f0000000000000012bafaac720000000000000013441050990000000000000013cd1f403100000000000000145afdb5ac0000000000000014fef9c27f0000000000000015a19ff19700000000000000164b511bab0000000000000017132073500000000000000017d5d36fd20000000000000018ac3768aa0000000000000019a3400a05000000000000001a954c62f2000000000000001b9e773835000000000000001cd8f80a87000000000000001e0b0f7724000000000000001f75bfa9e900000000000000211166bc7400000000000000228e04a44600000000000000245b433c6e00000000000000265fd92a4f00000000000000284d82ba29000000000000002b4268b967000000000000002e620f7b35000000000000003169335ab300000000000000355a466ac900000000000000391f85d4ca000000000000004182d6fb1a000000000000004cfe1588710000000000000051ee291564000000000000005ee3ff4588000000000000007f544a44c200000000000000a012317b02000000000000012309ce540100000000000001d1a94a200100000000000002ba7def3001000000000000048c27395001000000000000082f79cd90010000000000000f761ef610010000000000001e0369471001000000000000,bs0⟩,
  ⟨⟨251/2,126,561048,1772764111782296320636507762⟩,0x9e344bcc40009dc665bdf0009e3abfd160009dbfdc0c40009e421f7b50009db8686810009e4a8c0b90009dafec16b0009e542bb750009da644fa40009e5f2a2b00009d9b4d0640009e6bb8b320009d8ed956c0009e7a0c92e0009d80ba1450009e8a5c1980009d70b9d4b0009e9cf17ed0009d5e9c51e0009eb20ea9b0009d4a1dc650009ec9f6eba0009d32f23710009ee503dd90009d18c546d0009f03a0c3f0009cfb380e30009f262602d0009cd9df0960009f4cf98cb0009cb440b5e0009f789e2e90009c89d5deb0009fa99da440009c5a05cb60009fe08b2590009c242202a000a01e03f6c0009be763b53000a062acccd0009ba2eab77000a0af53aee0009b55b86a7000a104e184e0009afeaa20e000a1642915c0009a9c71a1f000a1ce261db0009a2d9972a000a2441118100099b0bd8b9000a2c71ca3f0009924df876000a3588d3c9000988a30363000a3f9fdb8300097dd70b90000a4ad17307000971e4f736000a573aeee7000964d5a742000a64fcbb1400095674df67000a743ab09d0009469710a1000a851df3e50009355556c1000a97d8a23700092283001d000aac98fdc800090de790f7000ac398b2460008f77f51b3000add1f8ef50008df21e425000af97a02eb0008c4997edf000b18f729700008a7e1d33f000b3bfbc6b7000888ab7253000b62f3cc78000866a79e7f000b8e6920b8000841fb3ae7000bbe97f97300081a4e5517000bf3647f280007ef0c199a000c2a2dfb8e0007c042c160000c60c6327f00078dccb2c6000c9b4bd4b7000756e1a1ee000cd8683d3500071b6c8d5d000d1543af540006db132be7000d566a418700069518c9c5000d9af5acf400064959049a000ddf453a8e0005f73f65e3000e280cec4900059d47d6f3000e759c996800053bf452b7000ec2c42e940004d1de054a000f14a2ce1300045d529884000f6cfd87b40003de0ac394000fc4d685930003534853e30010220571f90002ba2f8d7200108757f0400002126fe99a0010ec16620b0001587d6ced00115600461d00008adc9e440011cb7df1ef0000000000000012407d0c7f0000000000000012bafaac720000000000000013441050990000000000000013cd1f403100000000000000145afdb5ac0000000000000014fef9c27f0000000000000015a19ff19700000000000000164b511bab0000000000000017132073500000000000000017d5d36fd20000000000000018ac3768aa0000000000000019a3400a05000000000000001a954c62f2000000000000001b9e773835000000000000001cd8f80a87000000000000001e0b0f7724000000000000001f75bfa9e900000000000000211166bc7400000000000000228e04a44600000000000000245b433c6e00000000000000265fd92a4f00000000000000284d82ba29000000000000002b4268b967000000000000002e620f7b35000000000000003169335ab300000000000000355a466ac900000000000000391f85d4ca000000000000004182d6fb1a000000000000004cfe1588710000000000000051ee291564000000000000005ee3ff4588000000000000007f544a44c200000000000000a012317b02000000000000012309ce540100000000000001d1a94a200100000000000002ba7def3001000000000000048c27395001000000000000082f79cd90010000000000000f761ef610010000000000001e0369471001000000000000,bs16⟩,
  ⟨⟨126,253/2,591307,2289108889607960177560525465⟩,0x9d96c94d30009d23f3bbd0009d9d8cf3d0009d1d1b3b50009da5466700009d154faac0009dae183b80009d0c717820009db82a20a0009d025d80d0009dc3a91660009cf6ec7c00009dd0c75860009ce9f24d80009ddfba1c20009cdb3dced0009df0baf020009cca97f400009e04144690009cb7c2c4f0009e1a079d00009ca2789a70009e32db8d40009c8a6b69e0009e4eec5470009c6f448b90009e6ea3c770009c50a270f0009e925d22b0009c2e166c10009eba81c0c0009c072400b0009ee794d6f0009bdb4044e0009f1a22bfc0009ba9cdefa0009f52c1dfb0009b7219a9a0009f920ff2e0009b33578900009fd8b6d0c0009aeca0fbf000a0278932e0009a9cf06f3000a07f6ddbf0009a431a6ce000a0e13d5d400099ddcff4e000a14dfc7b3000996b9ec35000a1c6e2fd600098eb49950000a24d26343000985bf5693000a2e216cf900097bd9030f000a38751246000970cf0c6b000a43e849b00009649f3b2b000a50991a9c0009574dd344000a5ea81a56000948a7820d000a6e39c5060009388466a5000a7f78b5c5000926f8d774000a9296935d000913d7d1c7000aa7c312fe0008feee1d34000abf3984b50008e832d002000ad9420f350008cf7bc068000af629f0a60008b49a3cab000b16430b8b0008978408e5000b39f298c8000877e6de1b000b61a81f110008557cd699000b8deeda5a0008306500b9000bbe97f97300080840e9f8000bf3647f280007dc87fdec000c2a2dfb8e0007ad426246000c60c6327f00077a414229000c9b4bd4b7000742cb269f000cd8683d35000706c625ff000d1543af540006c5c668f5000d566a418700067f27060b000d9af5acf4000632bb1b0c000ddf453a8e0005dfd6c8be000e280cec4900058519b580000e759c9968000522ecb304000ec2c42e940004b7dbc9c0000f14a2ce130004425acfea000f6cfd87b40003c205f9bc000fc4d68593000336047c100010220571f900029bb5302e00108757f0400001f2859c760010ec16620b000136f183a400115600461d000067ce94f60011cb7df1ef0000000000000012407d0c7f0000000000000012bafaac720000000000000013441050990000000000000013cd1f403100000000000000145afdb5ac0000000000000014fef9c27f0000000000000015a19ff19700000000000000164b511bab0000000000000017132073500000000000000017d5d36fd20000000000000018ac3768aa0000000000000019a3400a05000000000000001a954c62f2000000000000001b9e773835000000000000001cd8f80a87000000000000001e0b0f7724000000000000001f75bfa9e900000000000000211166bc7400000000000000228e04a44600000000000000245b433c6e00000000000000265fd92a4f00000000000000284d82ba29000000000000002b4268b967000000000000002e620f7b35000000000000003169335ab300000000000000355a466ac900000000000000391f85d4ca000000000000004182d6fb1a000000000000004cfe1588710000000000000051ee291564000000000000005ee3ff4588000000000000007f544a44c200000000000000a012317b02000000000000012309ce540100000000000001d1a94a200100000000000002ba7def3001000000000000048c27395001000000000000082f79cd90010000000000000f761ef610010000000000001e0369471001000000000000,bs32⟩,
  ⟨⟨253/2,4055/32,605054,2928885287997564917044083034⟩,0x9d51d6f260009cdcc8bcf0009d58be5e90009cd5ccec80009d60a02470009ccdd9fd60009d699f6db0009cc4cffc90009d73e48e00009cba8b52c0009d7f9d0f20009caee42be0009d8cfb8a70009ca1ade200009d9c3544e0009c92b6b770009dad8532b0009c81c6e850009dc135d160009c6e9fbbf0009dd78887a0009c58fab400009df0c55bc0009c4088dd00009e0d49a0f0009c24f28ad0009e2d7ea300009c05d4fcf0009e51c0dfd0009be2c023f0009e7a7b1620009bbb362d50009ea830c3a0009b8eaa8650009edb6f7290009b5c7de300009f14cec800009b23fac410009f54ecd330009ae452f450009f9c75baf0009a9c9d0f60009fec3e1be0009a4bd061e000a0452be5b00099f0bd940000a0a81a556000998a17adf000a11611e8600099166e1cc000a1904a36c00098949262d000a217f9ede0009803b90ac000a2ae76cf00009763b2a70000a3555df0200096b15f9cc000a40e61d7c00095ecb0b7d000a4db676bb0009515c9cd9000a5be794ef00094297c1c9000a6b9e434e000932563737000a7d05b622000920aa3b1c000a904f682c00090d66a736000aa5abb5bd0008f85a92c6000abd569b520008e17acbf6000ad7986f1a0008c89c5f1c000af4bed2ab0008ad93b7ef000b151cce31000890540029000b3917e2d800087089b117000b6121279100084df2c73e000b8dc4549d000828abc167000bbe97f973000800535241000bf3647f280007d4664634000c2a2dfb8e0007a4ea17e7000c60c6327f000771abe4a6000c9b4bd4b7000739f8b8f0000cd8683d350006fdb4837a000d1543af540006bc6bb737000d566a418700067583dd63000d9af5acf4000628cc5832000ddf453a8e0005d58f009d000e280cec4900057a7b2f02000e759c9968000517eea840000ec2c42e940004ac6faf9b000f14a2ce1300043682df01000f6cfd87b40003b5b7e53b000fc4d685930003292a48f40010220571f900028e529de000108757f0400001e48173d30010ec16620b00012835f40c00115600461d0000586972330011cb7df1ef0000000000000012407d0c7f0000000000000012bafaac720000000000000013441050990000000000000013cd1f403100000000000000145afdb5ac0000000000000014fef9c27f0000000000000015a19ff19700000000000000164b511bab0000000000000017132073500000000000000017d5d36fd20000000000000018ac3768aa0000000000000019a3400a05000000000000001a954c62f2000000000000001b9e773835000000000000001cd8f80a87000000000000001e0b0f7724000000000000001f75bfa9e900000000000000211166bc7400000000000000228e04a44600000000000000245b433c6e00000000000000265fd92a4f00000000000000284d82ba29000000000000002b4268b967000000000000002e620f7b35000000000000003169335ab300000000000000355a466ac900000000000000391f85d4ca000000000000004182d6fb1a000000000000004cfe1588710000000000000051ee291564000000000000005ee3ff4588000000000000007f544a44c200000000000000a012317b02000000000000012309ce540100000000000001d1a94a200100000000000002ba7def3001000000000000048c27395001000000000000082f79cd90010000000000000f761ef610010000000000001e0369471001000000000000,bs48⟩,
  ⟨⟨4055/32,4071/32,637687,3279554730539799428769680291⟩,0x9cb6ff2ca0009c3ccbe5b0009cbe390e10009c357ef540009cc677c140009c2d31a320009ccfdfb8a0009c23c31ce0009cda9ab930009c190ebe70009ce6d76bb0009c0ceb7aa0009cf4c92360009bff2b7270009d04a57800009bef9b8ba0009d16aa7510009bde0262d0009d2b228f20009bca1f8760009d424f2fa0009bb3aa9000009d5c7b8710009b9a527af0009d7a0730b0009b7dbd4770009d9b5a7ab0009b5d857580009dc0d4bbc0009b3937dce0009deae39720009b10539790009e1a0b6a90009ae2484430009e4edc8110009aae720980009e89f0ffe0009a741681e0009ecbe7f6c0009a32622f80009f1572e1e00099e8654a40009f676a37c00099950feb70009fc2b24f7000993729f01000a0282cb7900098cd717c8000a098e9c20000985677d2b000a11620e1d00097d12c10e000a1a10c43a000973ce5c84000a23b0c6630009699335e0000a2e5c04b800095e30ab76000a3a2e24e2000951a8a499000a474603c7000943f8cdf7000a55c480e5000934ef22a6000a65cf2a960009246903ee000a7792745a00091273f70d000a8b3f88010008fee2859b000aa10844060008e988fc1b000ab92a0db00008d2570477000ad3edbaee0008b91fe42b000af1a1e0b500089dbf0bc7000b129bf25000088021c784000b374243be00085ff1c033000b60096c3500083cf5b2c2000b8d7e00fe0008174458ac000bbe97f9730007ee75f5e0000bf3647f280007c213753f000c2a2dfb8e0007921c4e51000c60c6327f00075e547bc6000c9b4bd4b700072617b781000cd8683d350006e945151c000d1543af540006a757a822000d566a418700065fcc84cf000d9af5acf40006126aa40f000ddf453a8e0005be64b47e000e280cec490005628d6c63000e759c99680004ff29aa63000ec2c42e94000492b2b10d000f14a2ce1300041bd2e10d000f6cfd87b4000399fdb22d000fc4d6859300030c3459460010220571f900027029636700108757f0400001c4ec1cf80010ec16620b0001070358c200115600461d000035b8bad00011cb7df1ef0000000000000012407d0c7f0000000000000012bafaac720000000000000013441050990000000000000013cd1f403100000000000000145afdb5ac0000000000000014fef9c27f0000000000000015a19ff19700000000000000164b511bab0000000000000017132073500000000000000017d5d36fd20000000000000018ac3768aa0000000000000019a3400a05000000000000001a954c62f2000000000000001b9e773835000000000000001cd8f80a87000000000000001e0b0f7724000000000000001f75bfa9e900000000000000211166bc7400000000000000228e04a44600000000000000245b433c6e00000000000000265fd92a4f00000000000000284d82ba29000000000000002b4268b967000000000000002e620f7b35000000000000003169335ab300000000000000355a466ac900000000000000391f85d4ca000000000000004182d6fb1a000000000000004cfe1588710000000000000051ee291564000000000000005ee3ff4588000000000000007f544a44c200000000000000a012317b02000000000000012309ce540100000000000001d1a94a200100000000000002ba7def3001000000000000048c27395001000000000000082f79cd90010000000000000f761ef610010000000000001e0369471001000000000000,bs55⟩,
  ⟨⟨4071/32,511/4,674290,4213847340929879625983249954⟩,0x9c1463bbd0009b949189f0009c1bf765d0009b8cec9cd0009c249b3e70009b843d5910009c2e7501b0009b7a61f9a0009c39affa60009b6f34b630009c467be320009b628b3790009c550cacb0009b54365030009c65988e30009b44016aa0009c7860bed0009b31b16b30009c8daf77e0009b1d0407e0009ca5c67540009b05aec870009cc0f42e90009aeb5e7bd0009cdf9a6760009acdb69df0009d0220b570009aac4eb360009d28e974c0009a86b05530009d5464fc00009a5c5742c0009d8518ee90009a2caeffe0009dbb989dd00099f70edb00009df88059100099bab732b0009e3c70a350009976cecd80009e8820cb5000992a5f1510009edc6cbf500098d4504c90009f3a378bc000987360fe20009fa269d9a000980667091000a0161b6b0000978bee8ed000a09683f470009703024b7000a124e1f22000966b1ec40000a1c2a037e00095c38c8b7000a27160242000950958361000a332e5819000943cd0668000a40925eb8000935d82d76000a4f6336f800092685e782000a5fc75652000915b76d92000a71ec5a91000903754995000a860333390008ef91b08c000a9c3f645d0008d9e66db8000ab4dfa6ca0008c25dbe36000ad02d75f50008a8c907a9000aee78842900088d0b2265000b101892f300086f0b2a74000b35751bac00084e6fd07f000b5f065edc00082b090d3a000b8d5983af000804e7837d000bbe97f9730007db9cadbb000bf3647f280007aebe4036000c2a2dfb8e00077e455a90000c60c6327f000749ec5407000c9b4bd4b70007111e62df000cd8683d350006d3b57b1d000d1543af540006911a5beb000d566a4187000648e2f07b000d9af5acf40005facd51db000ddf453a8e0005a5f3bd9c000e280cec490005494e3aab000e759c99680004e507624e000ec2c42e940004778abf0d000f14a2ce130003ffaa8d00000f6cfd87b400037cbc7f12000fc4d685930002eda605210010220571f900025056d72800108757f0400001a39965c90010ec16620b0000e3fc996500115600461d0000111ed2ff0011cb7df1ef0000000000000012407d0c7f0000000000000012bafaac720000000000000013441050990000000000000013cd1f403100000000000000145afdb5ac0000000000000014fef9c27f0000000000000015a19ff19700000000000000164b511bab0000000000000017132073500000000000000017d5d36fd20000000000000018ac3768aa0000000000000019a3400a05000000000000001a954c62f2000000000000001b9e773835000000000000001cd8f80a87000000000000001e0b0f7724000000000000001f75bfa9e900000000000000211166bc7400000000000000228e04a44600000000000000245b433c6e00000000000000265fd92a4f00000000000000284d82ba29000000000000002b4268b967000000000000002e620f7b35000000000000003169335ab300000000000000355a466ac900000000000000391f85d4ca000000000000004182d6fb1a000000000000004cfe1588710000000000000051ee291564000000000000005ee3ff4588000000000000007f544a44c200000000000000a012317b02000000000000012309ce540100000000000001d1a94a200100000000000002ba7def3001000000000000048c27395001000000000000082f79cd90010000000000000f761ef610010000000000001e0369471001000000000000,bs71⟩,
  ⟨⟨511/4,1027/8,720052,5495117361884678066846254546⟩,0x9b55bffa10009acf0c0280009b5dc131b0009ac6fc2fc0009b66e06a50009abdd60b30009b7144b7d0009ab376a750009b7d1b40d0009aa7b6dac0009b8a94de80009a9a6ac830009b99e60940009a8b61b120009bab4612d0009a7a6534b0009bbef9d000009a67382c40009bd54af310009a51961220009bee7c0170009a3931f770009c0adf3b20009a1db61270009c2ad89bc00099fec2d380009c4ecf4ac00099dbec2420009c77293bc00099b4b7ce30009ca4597c400099889d7860009cd6e7a59000995703b450009d0f6ac2b000991f3c0c50009d4e810e500098e0809940009d94cd4890009899f13180009de30ddc8000984a8f1bb0009e3a2206a00097f1391070009e9aebd15000978ca2ba90009f065cd88000971bd0e9d0009f7d948cd000969d39d31000a001cb7a40009610073c9000a094460170009573e13a3000a13679d4d00094c7be146000a1ea0b89e0009408c51b9000a2b0cb98e00093377db9b000a38cb6b3a00092531ad6b000a47fe478800091589d58d000a58ccf57d000904661470000a6b663fd90008f1c914f6000a7ffaf5190008dd84a86b000a96c09cad0008c7791409000aaff7499c0008af8a3020000acbe962c0000895872cb9000aeae810630008795b9c92000b0d4d78c300085ae75089000b3382cc53000839cd7960000b5e049163000815e8f1bf000b8d55b9ab0007ef432f7b000bbe97f9730007c565ad3d000bf3647f28000797f53142000c2a2dfb8e000766e36143000c60c6327f000731df3867000c9b4bd4b70006f8662d45000cd8683d350006ba4c2a2a000d1543af54000676e453bf000d566a418700062de1dbe6000d9af5acf40005def86607000ddf453a8e000589256147000e280cec4900052b8ccf2a000e759c99680004c63a528e000ec2c42e94000457894aba000f14a2ce130003de7aed6b000f6cfd87b400035a41d7a9000fc4d685930002c9a2bed40010220571f900022ad5723c00108757f04000017c533ab20010ec16620b0000bab487cd00115600461d0000000000000011cb7df1ef0000000000000012407d0c7f0000000000000012bafaac720000000000000013441050990000000000000013cd1f403100000000000000145afdb5ac0000000000000014fef9c27f0000000000000015a19ff19700000000000000164b511bab0000000000000017132073500000000000000017d5d36fd20000000000000018ac3768aa0000000000000019a3400a05000000000000001a954c62f2000000000000001b9e773835000000000000001cd8f80a87000000000000001e0b0f7724000000000000001f75bfa9e900000000000000211166bc7400000000000000228e04a44600000000000000245b433c6e00000000000000265fd92a4f00000000000000284d82ba29000000000000002b4268b967000000000000002e620f7b35000000000000003169335ab300000000000000355a466ac900000000000000391f85d4ca000000000000004182d6fb1a000000000000004cfe1588710000000000000051ee291564000000000000005ee3ff4588000000000000007f544a44c200000000000000a012317b02000000000000012309ce540100000000000001d1a94a200100000000000002ba7def3001000000000000048c27395001000000000000082f79cd90010000000000000f761ef610010000000000001e0369471001000000000000,bs88⟩,
  ⟨⟨1027/8,4129/32,771447,7465337722085768020340108302⟩,0x9a8f00d970009a00c6bb00009a977963d00099f8430b70009aa11eedb00099ee9c2f50009aac19a7900099e3adf6b0009ab898d5c00099d74fbbe0009ac6ce54c00099c95406b0009ad6eef0600099b9886c30009ae93390d00099a7b49b70009afde4b240009993994530009b154b2ca000997cef7a20009b2faad2d000996367ae70009b4d59c450009946a95620009b6ebdef40009926519670009b943e8560009901f078b0009bbe4546500098d907c9c0009bed478ef00098ab0ab880009c21cf8e300098775a8c00009c5c78671000983d42acd0009c9de19cd00097fbf67f80009ce6b0e4d00097b28e6370009d37ac69c000976002ee30009d91b5f610009703287be0009df5af208000969aaa2900009e64939170009625d09100009edf8985600095a2e78c20009f67cb0a300095113962c0009ffea3a2100094709bd57000a0a592de900093bfaee14000a15e4135200092fbb5df3000a22a8e381000922573c51000a30c7b95b000913bbc3b9000a40627a22000903ba3004000a51a233d10008f23d0169000a64b6b1f60008df40baa3000a79d0c9bb0008ca96c46e000a912834be0008b4262eaa000aaafe323700089bcc1d31000ac79e4ecb000881556ef4000ae75b66c4000864b6ddc7000b0a91c259000845c8948e000b31accb270008242a188a000b5d2d75ac0007ffc1ade0000b8d55b9ab0007d89143ff000bbe97f9730007ae19f22f000bf3647f28000780104c54000c2a2dfb8e00074e5e211e000c60c6327f000718a68222000c9b4bd4b70006de7a09a5000cd8683d3500069fa64cf8000d1543af5400065b67c93a000d566a4187000611906392000d9af5acf40005c1c8c797000ddf453a8e00056af02f14000e280cec4900050c58ba0d000e759c99680004a5ed932e000ec2c42e94000435f92527000f14a2ce130003bbade87b000f6cfd87b400033619af48000fc4d685930002a3dedcb50010220571f900020380d97700108757f04000015323d3930010ec16620b00008f6a388f00115600461d0000000000000011cb7df1ef0000000000000012407d0c7f0000000000000012bafaac720000000000000013441050990000000000000013cd1f403100000000000000145afdb5ac0000000000000014fef9c27f0000000000000015a19ff19700000000000000164b511bab0000000000000017132073500000000000000017d5d36fd20000000000000018ac3768aa0000000000000019a3400a05000000000000001a954c62f2000000000000001b9e773835000000000000001cd8f80a87000000000000001e0b0f7724000000000000001f75bfa9e900000000000000211166bc7400000000000000228e04a44600000000000000245b433c6e00000000000000265fd92a4f00000000000000284d82ba29000000000000002b4268b967000000000000002e620f7b35000000000000003169335ab300000000000000355a466ac900000000000000391f85d4ca000000000000004182d6fb1a000000000000004cfe1588710000000000000051ee291564000000000000005ee3ff4588000000000000007f544a44c200000000000000a012317b02000000000000012309ce540100000000000001d1a94a200100000000000002ba7def3001000000000000048c27395001000000000000082f79cd90010000000000000f761ef610010000000000001e0369471001000000000000,bs108⟩,
  ⟨⟨4129/32,4141/32,802447,10377725392110710410598681933⟩,0x9a1e879b6000998be17be0009a27460fe00099831a2e10009a313a43e0009979284280009a3c8cded000996de6cc00009a496e75e00099612c48c0009a581165a0009952ca5630009a68aa8f300099428d9120009a7b73f3e00099303c8910009a90b8136000991b96b2f0009aa8bf270000990453b5f0009ac3cdf6700098ea2287d0009ae23cca100098cca90760009b04727f200098ab826c40009b2ad686f00098863c8380009b55d4cd6000985c56d450009b85e3bff000982d41ee50009bbb8f45000097f85c0c60009bf774e8a00097bced0f60009c3a3493b000977a247b40009c8475f0f000972f165db0009cd703b5b00096dab64590009d32c0b60000967bd280e0009d988e8c70009611146cf0009e096ee6a0009599f02970009e868b4b30009514924f70009f111eec0000948057a300009faa79c8e00093dd2fdd8000a054205d5000932989eaf000a10fbd8e30009262b9146000a1df3a5750009189a22be000a2c49a1e6000909ce2b15000a3c1ff6e50008f999918e000a4da0902b0008e7e989b3000a60fbb0610008d4b71602000a766243750008bfd363c9000a8e0d4c810008a9295f7e000aa83e98c3000890925cff000ac5427156000875d9ea03000ae56cbe6d000858f9f4a7000b091ad2a9000839c64e7d000b30b98cdd000817dc6692000b5ccc60980007f328fe39000b8d55b9ab0007cba9bd82000bbe97f9730007a0daf6b3000bf3647f280007727a3a13000c2a2dfb8e0007406ce11c000c60c6327f00070a4f3766000c9b4bd4b70006cfbcb92a000cd8683d350006907f6208000d1543af5400064bc6cd82000d566a4187000601765586000d9af5acf40005b1306924000ddf453a8e000559c314ff000e280cec490004fa9ab23a000e759c99680004938ff543000ec2c42e94000422e3a4a7000f14a2ce130003a7e43b6e000f6cfd87b40003218aa020000fc4d6859300028e65b20a0010220571f90001ed23d63400108757f04000013bb8d6b00010ec16620b000076cccf6e00115600461d0000000000000011cb7df1ef0000000000000012407d0c7f0000000000000012bafaac720000000000000013441050990000000000000013cd1f403100000000000000145afdb5ac0000000000000014fef9c27f0000000000000015a19ff19700000000000000164b511bab0000000000000017132073500000000000000017d5d36fd20000000000000018ac3768aa0000000000000019a3400a05000000000000001a954c62f2000000000000001b9e773835000000000000001cd8f80a87000000000000001e0b0f7724000000000000001f75bfa9e900000000000000211166bc7400000000000000228e04a44600000000000000245b433c6e00000000000000265fd92a4f00000000000000284d82ba29000000000000002b4268b967000000000000002e620f7b35000000000000003169335ab300000000000000355a466ac900000000000000391f85d4ca000000000000004182d6fb1a000000000000004cfe1588710000000000000051ee291564000000000000005ee3ff4588000000000000007f544a44c200000000000000a012317b02000000000000012309ce540100000000000001d1a94a200100000000000002ba7def3001000000000000048c27395001000000000000082f79cd90010000000000000f761ef610010000000000001e0369471001000000000000,bs129⟩,
  ⟨⟨4141/32,2073/16,815729,12560268255736407009934296104⟩,0x99f01fba6000995b9d7df00099f8fb8b60009952b9d990009a0310c5b0009948a87c40009a0e8838d000993d4428e0009a1b930c50009930630270009a2a63cd60009921d644c0009a3b2f60a00099116a2530009a4e3046200098fee4bb70009a63b1cf800098ea04f890009a7bfbecf00098d281ed10009a9753d7100098b809ef90009ab612b8e000989a4236c0009ad89fc8e0009878c52a90009aff629f200098531faa40009b2ac80e00009828d04bb0009b5b46e6800097f94684c0009b916bd2200097c3df4b90009bcdd560a0009787e10890009c112392b000974479a160009c5bfef1f00096f8bb5740009caf341b700096a3979f50009d0ba63ab0009643da3de0009d7236fa900095d82cc770009de3ea96e000956015deb0009e61ebd3400094d9b3ef20009eed7669e00094446b6210009f87dc4d800093a036ae8000a032a3dc400092eb70756000a0ef79096000922372978000a1c048e1d00091492fe7a000a2a717445000905b2f7f8000a3a6088ff0008f5694418000a4bfc17700008e3a43455000a5f748dd50008d05b587a000a74fae5870008bb5fc543000a8cc8ac050008a49e0007000aa71fe32d00088bedc8fb000ac44d269c0008711a2259000ae4a4d18e0008541f2148000b08849b82000834cecae0000b305a0824000812c5b13e000b5ca9921d0007edf344c4000b8d55b9ab0007c6536877000bbe97f97300079b60759d000bf3647f2800076cdbb3e9000c2a2dfb8e00073aa8a4d6000c60c6327f00070460c6d1000c9b4bd4b70006c9a41653000cd8683d3500068a3b11c9000d1543af540006455000d3000d566a41870005facd75a7000d9af5acf40005aa534afe000ddf453a8e000552a872d3000e280cec490004f3441ed8000e759c996800048bf760af000ec2c42e9400041aff0221000f14a2ce1300039fb513de000f6cfd87b400031909d566000fc4d685930002858413bf0010220571f90001e3e3fb5100108757f0400001320952880010ec16620b00006c9e8edf00115600461d0000000000000011cb7df1ef0000000000000012407d0c7f0000000000000012bafaac720000000000000013441050990000000000000013cd1f403100000000000000145afdb5ac0000000000000014fef9c27f0000000000000015a19ff19700000000000000164b511bab0000000000000017132073500000000000000017d5d36fd20000000000000018ac3768aa0000000000000019a3400a05000000000000001a954c62f2000000000000001b9e773835000000000000001cd8f80a87000000000000001e0b0f7724000000000000001f75bfa9e900000000000000211166bc7400000000000000228e04a44600000000000000245b433c6e00000000000000265fd92a4f00000000000000284d82ba29000000000000002b4268b967000000000000002e620f7b35000000000000003169335ab300000000000000355a466ac900000000000000391f85d4ca000000000000004182d6fb1a000000000000004cfe1588710000000000000051ee291564000000000000005ee3ff4588000000000000007f544a44c200000000000000a012317b02000000000000012309ce540100000000000001d1a94a200100000000000002ba7def3001000000000000048c27395001000000000000082f79cd90010000000000000f761ef610010000000000001e0369471001000000000000,bs141⟩,
  ⟨⟨2073/16,130,854097,13577551857355308037059208977⟩,0x996ea7ce700098d4d89e30009977d728600098cba489600099824a4e000098c139f4a000998e2a60000098b572bf6000999baa37900098a8240a000099aafcde900098991e00200099bc5730a00098882bb1900099cff5327000987511e3500099e624753000985f8e15000099ff2c063000984755a9f0009a1b527f6000982c153b60009a3af37ce000980d702640009a5e7713100097eafe8400009a86456b100097c44a95d0009ab2cddfc0009798d04db0009ae4882e80009767fbfe70009b1c034b10009731270cd0009b59e0aa200096f393bbb0009b9ec057b00096ae6b5d50009beb4d7ac0009660bb2100009c405a1be00096096e8a70009c9eca15100095a74a2940009d077f6d50009538fbca60009d7b85b9b00094be3e1470009dfc0ad3a0009435048f30009e8a4c22e000939cc90680009f27a157200092f5a3fe70009fd5959f3000923db751a000a095d808f00091726f533000a16a618d80009094e601a000a25536a260008fa363cdb000a358810680008e9b17fee000a476f6d560008d7b19aaf000a5b3a57670008c42a0fea000a7119f9ea0008aeebaf9e000a89496c0a000897e776f1000aa40b2ff300087ef0bce4000ac1acd636000863d0fd70000ae28409150008468a534e000b06ef7d26000826e9bb60000b2f5ea3fa000804895db7000b5c58d45d0007df602cbb000b8d55b9ab0007b765180f000bbe97f97300078c0cf43c000bf3647f2800075d236e93000c2a2dfb8e00072a86e025000c60c6327f0006f3c8f109000c9b4bd4b70006b8963541000cd8683d35000678b300c0000d1543af540006333ab3a8000d566a41870005e82c12cd000d9af5acf40005971fc198000ddf453a8e00053ec8d25b000e280cec490004debcce25000e759c9968000476b76a1a000ec2c42e94000404ea4859000f14a2ce13000388cfe21a000f6cfd87b400030140423b000fc4d6859300026caba15a0010220571f90001ca03e85a00108757f040000116f0e0470010ec16620b00005023916c00115600461d0000000000000011cb7df1ef0000000000000012407d0c7f0000000000000012bafaac720000000000000013441050990000000000000013cd1f403100000000000000145afdb5ac0000000000000014fef9c27f0000000000000015a19ff19700000000000000164b511bab0000000000000017132073500000000000000017d5d36fd20000000000000018ac3768aa0000000000000019a3400a05000000000000001a954c62f2000000000000001b9e773835000000000000001cd8f80a87000000000000001e0b0f7724000000000000001f75bfa9e900000000000000211166bc7400000000000000228e04a44600000000000000245b433c6e00000000000000265fd92a4f00000000000000284d82ba29000000000000002b4268b967000000000000002e620f7b35000000000000003169335ab300000000000000355a466ac900000000000000391f85d4ca000000000000004182d6fb1a000000000000004cfe1588710000000000000051ee291564000000000000005ee3ff4588000000000000007f544a44c200000000000000a012317b02000000000000012309ce540100000000000001d1a94a200100000000000002ba7def3001000000000000048c27395001000000000000082f79cd90010000000000000f761ef610010000000000001e0369471001000000000000,bs146⟩]

private def lookup : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10]

private theorem indices : ∀ j : Fin (hybridCount row), lookup[j.val]! < bins.size := by
  decide +kernel

private def binId (j : Fin (hybridCount row)) : Fin bins.size := ⟨lookup[j.val]!,indices j⟩

private theorem covers : ∀ j : Fin (hybridCount row), (bins[(binId j).val]).Covers row j := by
  decide +kernel

private theorem memberships : ∀ u : Fin bins.size, ∀ b ∈ (bins[u.val]).bs, b.segment ∈ segments := by
  decide +kernel

private theorem price0 : bins[0]!.Check row := by decide +kernel

private theorem price1 : bins[1]!.Check row := by decide +kernel

private theorem price2 : bins[2]!.Check row := by decide +kernel

private theorem price3 : bins[3]!.Check row := by decide +kernel

private theorem price4 : bins[4]!.Check row := by decide +kernel

private theorem price5 : bins[5]!.Check row := by decide +kernel

private theorem price6 : bins[6]!.Check row := by decide +kernel

private theorem price7 : bins[7]!.Check row := by decide +kernel

private theorem price8 : bins[8]!.Check row := by decide +kernel

private theorem price9 : bins[9]!.Check row := by decide +kernel

private theorem price10 : bins[10]!.Check row := by decide +kernel

private theorem prices : ∀ u : Fin bins.size, (bins[u.val]).Check row := by
  intro u
  fin_cases u
  · exact price0
  · exact price1
  · exact price2
  · exact price3
  · exact price4
  · exact price5
  · exact price6
  · exact price7
  · exact price8
  · exact price9
  · exact price10

def States : Prop :=
  ∀ u : Fin bins.size, At (bins[u.val]).slab.top (bins[u.val]).z

theorem receipt_of_states (states : States) (j : Fin (hybridCount row)) : HybridCellBound row j .marked :=
  marked_sound (prices (binId j)) (states (binId j)) (covers j)
    (fun _ h => segments_valid _ (memberships (binId j) _ h))

private theorem checkedStates : States := by
  intro u
  fin_cases u
  · exact HybridGroupA.state532336
  · exact HybridGroupA.state561048
  · exact HybridGroupA.state591307
  · exact HybridGroupA.state605054
  · exact HybridGroupA.state637687
  · exact HybridGroupA.state674290
  · exact HybridGroupA.state720052
  · exact HybridGroupA.state771447
  · exact HybridGroupA.state802447
  · exact HybridGroupA.state815729
  · exact HybridGroupA.state854097

theorem receipt (j : Fin (hybridCount row)) : HybridCellBound row j .marked :=
  receipt_of_states checkedStates j

end LegendreP2.Proofs.H25.FutureHybrid38Marked
