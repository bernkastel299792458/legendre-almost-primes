import Wheel.DirectGrid

namespace LegendreP2.Proofs.H25.WheelTables.ChunkGrid
open LegendreP2.Skeleton FutureWheel37Sieve FutureWheel37Scaled FutureWheel37Base
  FutureWheel37Data19 FutureWheel37Table

private theorem dropUpper {u W : ℕ} (d : ℕ) (xs : List ℕ) (b : ℕ)
    (h : UBu u W b xs) : UBu u W (b+d) (xs.drop d) := by
  induction d generalizing xs b with
  | zero => simpa using h
  | succ d ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      have step := ih xs (b+1) (UBu_cons.mp h).2
      simpa only [List.drop_succ_cons,show b+1+d=b+(d+1) by omega] using step

private theorem dropLower {u W : ℕ} (d : ℕ) (xs : List ℕ) (b : ℕ)
    (h : LBu u W b xs) : LBu u W (b+d) (xs.drop d) := by
  induction d generalizing xs b with
  | zero => simpa using h
  | succ d ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      have step := ih xs (b+1) (LBu_cons.mp h).2
      simpa only [List.drop_succ_cons,show b+1+d=b+(d+1) by omega] using step

structure State where
  smallHi : List ℕ
  smallLo : List ℕ
  outerHi : List ℕ
  outerLo : List ℕ

def State.valid (x : State) (u W b : ℕ) : Prop :=
  UBu u W 0 x.smallHi ∧ LBu u W 0 x.smallLo ∧ UBu u W b x.outerHi ∧ LBu u W b x.outerLo

def next (p b : ℕ) (x : State) : State :=
  ⟨stepHi p x.smallHi x.smallLo 0, stepLo p x.smallLo x.smallHi 0,
    stepHi p x.outerHi (x.smallLo.drop (b/p)) (b%p),
    stepLo p x.outerLo (x.smallHi.drop (b/p)) (b%p)⟩

theorem next_valid {x : State} {u W b p : ℕ} (v : x.valid u W b) (pp : p.Prime) (hp : p.Coprime W) :
    (next p b x).valid u (p*W) b := by
  obtain ⟨smallHi,smallLo,outerHi,outerLo⟩ := v
  have loc : p*(b/p)+b%p=b := Nat.div_add_mod b p
  have up := dropUpper (b/p) _ 0 smallHi
  have down := dropLower (b/p) _ 0 smallLo
  simp only [Nat.zero_add] at up down
  refine ⟨stepHi_ubu pp hp _ _ 0 0 pp.pos smallHi smallLo,
    stepLo_lbu pp hp _ _ 0 0 pp.pos smallLo smallHi,?_,?_⟩
  · simpa only [loc,next] using stepHi_ubu pp hp _ _ (b/p) (b%p) (Nat.mod_lt _ pp.pos) (loc.symm ▸ outerHi) down
  · simpa only [loc,next] using stepLo_lbu pp hp _ _ (b/p) (b%p) (Nat.mod_lt _ pp.pos) (loc.symm ▸ outerLo) up

def run (ps : List ℕ) (b : ℕ) (x : State) := ps.foldl (fun s p => next p b s) x

theorem run_valid (ps : List ℕ) (u W b : ℕ) (x : State) (v : x.valid u W b)
    (hp : ∀ p∈ps, p.Prime) (hc : coprimeAll W ps=true) : (run ps b x).valid u (modulus W ps) b := by
  induction ps generalizing W x with
  | nil => exact v
  | cons p ps ih =>
    simp only [coprimeAll,Bool.and_eq_true] at hc
    exact ih (p*W) _ (next_valid v (hp p List.mem_cons_self) (Nat.eq_of_beq_eq_true hc.1))
      (fun q h => hp q (List.mem_cons_of_mem _ h)) hc.2

def seed (u b len short : ℕ) : State :=
  ⟨DirectGrid.samples hi2310.toArray u 0 short,DirectGrid.samples lo2310.toArray u 0 short,
   DirectGrid.samples hi2310.toArray u b len,DirectGrid.samples lo2310.toArray u b len⟩

def refine19 (u b : ℕ) (x : State) : State :=
  let hi := decAux u 0 hi19
  let lo := decAux u 0 lo19
  ⟨tightHi x.smallHi hi,tightLo x.smallLo lo,tightHi x.outerHi (hi.drop b),tightLo x.outerLo (lo.drop b)⟩

def upper (P : PrimeTail) (u b len short : ℕ) : List ℕ :=
  (run P.primes b (refine19 u b (run [13,17,19] b (seed u b len short)))).outerHi

theorem sound (P : PrimeTail) (u b len short : ℕ) (hu : 0<u) :
    UBu u P.wheel.period b (upper P u b len short) := by
  obtain ⟨hi,lo⟩ := DirectGrid.sample_bounds u 0 short
  obtain ⟨hi',lo'⟩ := DirectGrid.sample_bounds u b len
  have init : (seed u b len short).valid u 2310 b := ⟨hi,lo,hi',lo'⟩
  obtain ⟨a,b',c,d⟩ := run_valid [13,17,19] _ _ _ _ init p1 c1
  have upper19 := dec_ub hu _ 0 0 0 (by simp) h1
  have lower19 := dec_lb hu _ 0 0 0 (by simp) l1
  have U := dropUpper b _ 0 upper19
  have L := dropLower b _ 0 lower19
  simp only [Nat.zero_add] at U L
  exact (run_valid P.primes u _ b _ (show (refine19 u b _).valid u (modulus 2310 [13,17,19]) b from
    ⟨tightHi_ubu _ _ 0 a upper19,tightLo_lbu _ _ 0 b' lower19,
      tightHi_ubu _ _ b c U,tightLo_lbu _ _ b d L⟩) P.prime P.coprime).2.2.1

theorem certified (P : PrimeTail) (u b len short : ℕ) (hu : 0<u) (cs : List (ℕ×ℕ))
    (ok : chk (upper P u b len short) 0 cs=true) : P.wheel.CapTable (absTableU u b cs) := by
  have h := chk_sound_u (u:=u) (W:=P.wheel.period) _ b 0 cs ok (sound P u b len short hu)
  exact claims_abs_u cs b (by simpa only [Nat.add_zero] using h)

#print axioms certified
end LegendreP2.Proofs.H25.WheelTables.ChunkGrid
