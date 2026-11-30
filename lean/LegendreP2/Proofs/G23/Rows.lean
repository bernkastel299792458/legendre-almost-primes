import LegendreP2.Skeleton.Low

/-! S9 §§3–4. The prices are the 31 V8 `slab_prices.tsv` rows, with
the lower main terms and upper remainder charges stored separately.
Each grid cell includes both endpoints. -/

namespace LegendreP2.Proofs.G23
open LegendreP2.Skeleton
noncomputable section

abbrev TagIndex := Fin 31

def tagRow (i : TagIndex) : LowRow := lowRows[i.val]'(by
  have h : lowRows.length = 38 := by decide
  omega)

theorem tagRow_mem (i : TagIndex) : tagRow i ∈ lowRows :=
  List.getElem_mem ..

set_option maxRecDepth 8000 in
/-- The rational signs used for the marked weight, unit and odd-lattice error. -/
theorem low_row_signs : ∀ s ∈ lowRows,
    0 < s.band.lo ∧ 0 < s.band.tau ∧ (0 < s.band.delta ∧ s.band.delta ≤ 1/2) ∧
    0 ≤ s.band.curve ∧ s.band.V ≤ s.band.a ∧ s.band.V ≤ s.band.U ∧ 1/3 < s.band.U := by
  decide +kernel

set_option maxRecDepth 8000 in
theorem min_margin : ∀ s ∈ lowRows,
    175457/25000000 ≤ s.band.grant - s.band.cost ∧
      (s.band.grant - s.band.cost = 175457/25000000 ↔ s = tagRow 18) := by decide +kernel

def rootQuote (s : LowRow) : ℚ :=
  match s.method with | .allTags _ x _ _ => x | .hybrid => 0

def markedQuote (s : LowRow) : ℚ :=
  match s.method with | .allTags _ _ y _ => y | .hybrid => 0

structure Quote where
  rootMain : ℚ
  rootFee : ℚ
  markedMain : ℚ
  markedFee : ℚ
  deriving DecidableEq

def tagQuote (i : TagIndex) : Quote := (#[
  ⟨1.111796155312037, 0.033435644587683, 0, 0⟩,
  ⟨1.146364843215148, 0.033869644715432, 0, 0⟩,
  ⟨1.173348530719150, 0.025649199161666, 0, 0⟩,
  ⟨1.209417568949821, 0.026473842331430, 0, 0⟩,
  ⟨1.279881993711801, 0.028138164300152, 0, 0⟩,
  ⟨1.314981729484900, 0.023968735118018, 0, 0⟩,
  ⟨1.364495929590499, 0.021633464550750, 0.006757142478293, 0.001624079412888⟩,
  ⟨1.380449452077578, 0.018720753815374, 0.011219374924469, 0.002157758587001⟩,
  ⟨1.461675798767519, 0.016276805886256, 0.016352634312367, 0.001920882531182⟩,
  ⟨1.446516523463342, 0.020152447945184, 0.026739868114395, 0.002607482732774⟩,
  ⟨1.453768712639983, 0.018719394554266, 0.024457142624770, 0.003013638582738⟩,
  ⟨1.519799681206796, 0.028292113868048, 0.028095247955523, 0.004565728214379⟩,
  ⟨1.524585172549695, 0.021785933940793, 0.030379339380330, 0.003788031618444⟩,
  ⟨1.615464275603345, 0.026718924495020, 0.027748837502446, 0.003232553217785⟩,
  ⟨1.838110270453907, 0.017066154828305, 0.040552041589768, 0.002501087070722⟩,
  ⟨1.837576695353224, 0.013646718178776, 0.053236582523491, 0.002722514457565⟩,
  ⟨1.857522746054839, 0.013808200964318, 0.079554548806774, 0.003875987646604⟩,
  ⟨1.943569576256336, 0.014352791457161, 0.092663671310362, 0.003781442063879⟩,
  ⟨1.978328201380070, 0.015364439390268, 0.110678882898741, 0.004840488687299⟩,
  ⟨2.076648853883062, 0.009442566389873, 0.124633470307117, 0.002232956170580⟩,
  ⟨2.122367431214639, 0.008898519085906, 0.151936593777711, 0.003772717944000⟩,
  ⟨2.124591083474344, 0.008513315208163, 0.168805624366774, 0.002696948307796⟩,
  ⟨2.231480426478578, 0.005346297714316, 0.180171745976500, 0.001820980013089⟩,
  ⟨2.347253090097641, 0.003292925156148, 0.184859311704955, 0.001933263991324⟩,
  ⟨2.348914210200537, 0.003282463004766, 0.191952772506303, 0.001218899675473⟩,
  ⟨2.351180650061395, 0.003332148680998, 0.192756803569159, 0.001267792750238⟩,
  ⟨2.397123831704270, 0.002293384505994, 0.213308069016059, 0.001425544291823⟩,
  ⟨2.471132718237238, 0.002089418015295, 0.215991789794941, 0.000773184931492⟩,
  ⟨2.599920029612188, 0.000739064717935, 0.216938236792819, 0.000466855225242⟩,
  ⟨2.601762236709182, 0.001067079263736, 0.226126588192050, 0.000731913126724⟩,
  ⟨2.602714331432387, 0.000905076828884, 0.231361197643368, 0.000659667553212⟩
  ] : Array Quote)[i.val]'(by exact i.isLt)

def cellCount (i : TagIndex) : ℕ :=
  ⌈32*((tagRow i).band.hi.getD 0 - (tagRow i).band.lo)⌉₊

def cellLeft (i : TagIndex) (j : ℕ) : ℚ := (tagRow i).band.lo + j/32

def InCell (i : TagIndex) (j : Fin (cellCount i)) (n : ℕ) : Prop :=
  (cellLeft i j.val : ℝ) ≤ logX n ∧ logX n ≤ (cellLeft i (j.val+1) : ℝ)

set_option maxRecDepth 8000 in
theorem tag_prices : ∀ i : TagIndex,
    rootQuote (tagRow i) ≤ (tagQuote i).rootMain - (tagQuote i).rootFee ∧
    markedQuote (tagRow i) ≤ (tagQuote i).markedMain - (tagQuote i).markedFee := by
  decide +kernel

set_option maxRecDepth 8000 in
theorem tag_endpoints : ∀ i : TagIndex, 0 < cellCount i ∧
    (tagRow i).band.hi = some (cellLeft i (cellCount i)) := by decide +kernel

theorem exists_tagIndex (s : LowRow) (hs : s ∈ lowRows) (sm : Bool) (x y b : ℚ)
    (hf : s.method = .allTags sm x y b) : ∃ i : TagIndex, tagRow i = s := by
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hs
  have hhybrid : ∀ k : Fin lowRows.length, 31 ≤ k.val →
      (lowRows.get k).method = .hybrid := by decide +kernel
  have hj : j.val < 31 := by
    by_contra! h
    rw [hhybrid j h] at hf
    contradiction
  exact ⟨⟨j.val,hj⟩, rfl⟩

theorem exists_cell (i : TagIndex) (n : ℕ) (hc : (tagRow i).band.Contains (logX n)) :
    ∃ j : Fin (cellCount i), InCell i j n := by
  obtain ⟨hcount, hhi⟩ := tag_endpoints i
  have hl := hc.1
  have hu := hc.2 _ (by rw [hhi]; rfl)
  let a : ℝ := 32*(logX n - ((tagRow i).band.lo : ℝ))
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hLE : a ≤ (cellCount i : ℝ) := by
    dsimp [a]
    unfold cellLeft at hu
    push_cast at hu
    linarith
  let j := min ⌊a⌋₊ (cellCount i - 1)
  have hj : j < cellCount i := lt_of_le_of_lt (min_le_right ..) (by omega)
  have hjl : (j:ℝ) ≤ a := (Nat.cast_le.mpr (min_le_left ..)).trans (Nat.floor_le ha)
  have hju : a ≤ (j:ℝ)+1 := by
    by_cases h : ⌊a⌋₊ ≤ cellCount i - 1
    · simpa [j, min_eq_left h] using (Nat.lt_floor_add_one a).le
    · have he : cellCount i - 1 + 1 = cellCount i := by omega
      rw [show j = cellCount i - 1 from min_eq_right (le_of_not_ge h), ← Nat.cast_add_one, he]
      exact hLE
  refine ⟨⟨j,hj⟩, ?_⟩
  unfold InCell cellLeft
  push_cast
  dsimp [a] at hjl hju
  constructor <;> linarith

theorem unitMass_nonneg (i : TagIndex) (n : ℕ) (hc : (tagRow i).band.Contains (logX n)) :
    0 ≤ (tagRow i).band.unitMass n := by
  obtain ⟨hlo,hτ,⟨_,hδ⟩,_⟩ := low_row_signs _ (tagRow_mem i)
  have hδ' : ((tagRow i).band.delta:ℝ) ≤ ((1/2:ℚ):ℝ) := Rat.cast_le.mpr hδ
  push_cast at hδ'
  have hτ' : 0 < ((tagRow i).band.tau:ℝ) := Rat.cast_pos.mpr hτ
  have hL := (Rat.cast_pos.mpr hlo).trans_le hc.1
  exact div_nonneg (mul_nonneg (by linarith) (by positivity)) (mul_nonneg hτ'.le hL.le)

end
end LegendreP2.Proofs.G23
