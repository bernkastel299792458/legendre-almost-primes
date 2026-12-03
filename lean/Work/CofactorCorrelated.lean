import BernsteinPanels
import CofactorMixedDensity
-- BernsteinResidual

namespace ClosedCusp.BernsteinResidual

/-- An outward rational residual, including a positive unpaid singleton, is compared to
the signed Selberg coefficient on the full log-prime interval. -/
def check (A B E C V K T l h : ℚ) (depth : ℕ) : Bool :=
  decide (0 < E ∧ 0 ≤ C ∧ 0 ≤ K ∧ 0 ≤ T ∧ 0 ≤ l ∧ 0 < h) &&
  (decide (min (h/E-V) (C*(h/E)^2) ≤ T) ||
    BernsteinPanels.check A B E (C-T*(E/h)^2) (V+T) K depth l h)

theorem sound {A B E C V K T l h : ℚ} {x w s : ℝ} {depth : ℕ}
    (ok : check A B E C V K T l h depth=true)
    (xl : (l:ℝ) ≤ x) (xh : x ≤ (h:ℝ))
    (linear : w ≤ x/E-V) (curved : w ≤ C*(x/E)^2)
    (coef : (A:ℝ)+B*x ≤ s) : max 0 (w-K*s^2) ≤ (T:ℝ) := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨e0,c0,k0,t0,l0,h0⟩,either⟩ := ok
  have ep : 0 < (E:ℝ) := Rat.cast_pos.mpr e0
  have hp : 0 < (h:ℝ) := Rat.cast_pos.mpr h0
  have xp : 0 ≤ x := (Rat.cast_nonneg.mpr l0).trans xl
  have tp : 0 ≤ (T:ℝ) := Rat.cast_nonneg.mpr t0
  apply max_le tp
  rcases either with trivial|cert
  · have pq : x/(E:ℝ) ≤ (h:ℝ)/E := div_le_div_of_nonneg_right xh ep.le
    have b := min_le_min (sub_le_sub_right pq (V:ℝ))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg xp ep.le) pq 2) (Rat.cast_nonneg.mpr c0))
    have bound := (Rat.cast_le (K:=ℝ)).mpr trivial
    push_cast at bound
    exact (sub_le_self _ (mul_nonneg (Rat.cast_nonneg.mpr k0) (sq_nonneg s))).trans
      ((le_min linear curved).trans (b.trans bound))
  · have amp : x/(h:ℝ) ≤ 1 := (div_le_one hp).mpr xh
    have sqr:=pow_le_pow_left₀ (div_nonneg xp hp.le) amp 2
    have shift : (T:ℝ)*(x/h)^2 ≤ T := by
      simpa using mul_le_mul_of_nonneg_left sqr tp
    have quad : w-(T:ℝ) ≤ ((C-T*(E/h)^2:ℚ):ℝ)*(x/E)^2 := by
      push_cast
      calc w-(T:ℝ) ≤ (C:ℝ)*(x/E)^2-(T:ℝ)*(x/h)^2 := by linarith only [curved,shift]
           _ = _ := by field_simp [ep.ne',hp.ne'] <;> ring
    have lin : w-(T:ℝ) ≤ x/E-((V+T:ℚ):ℝ) := by push_cast;linarith only [linear]
    have spent := BernsteinPanels.sound depth cert xl xh lin quad coef
    linarith only [spent]

#print axioms sound
end ClosedCusp.BernsteinResidual

-- CofactorAffine

namespace ClosedCusp.CofactorAffine
open LegendreP2.Skeleton LegendreP2.Proofs G25 H25 K2 K2.PhaseSquareA
open S9Harmonic S8CofactorBin Finset

structure Line where
  a : ℚ
  b : ℚ
  deriving Repr

def Line.atQ (v : Line) (x : ℚ) := v.a+v.b*x
def raw (rule : Rule) (s : SecondaryGram.Quote) (b : FlexSlab) : Line :=
  let rho := (b.lowN:ℚ)/(b.lowN-1)
  ⟨1-rho*(s.logHi+37/25-rule.credit)/s.floor,rho/s.floor⟩

def fits (v : Line) (rule : Rule) (s : SecondaryGram.Quote) (b : FlexSlab) : Bool :=
  decide (v.a=0 ∧ v.b=0) ||
  (decide (v.atQ b.lowLog ≤ 1 ∧ v.atQ b.highLog ≤ 1) &&
  (decide (s.cut ≤ b.lowN) || decide
    (v.atQ b.lowLog ≤ (raw rule s b).atQ b.lowLog ∧
    v.atQ b.highLog ≤ (raw rule s b).atQ b.highLog)))

theorem between {a b c d l h x : ℝ} (lx : l ≤ x) (xh : x ≤ h)
    (lo : a+b*l ≤ c+d*l) (hi : a+b*h ≤ c+d*h) : a+b*x ≤ c+d*x := by
  by_cases slopes : b ≤ d
  · nlinarith only [lo,mul_nonneg (sub_nonneg.mpr slopes) (sub_nonneg.mpr lx)]
  · nlinarith only [hi,mul_nonneg (sub_nonneg.mpr (le_of_not_ge slopes)) (sub_nonneg.mpr xh)]

/-- A prime-dependent affine certificate for the signed secondary coefficient, using the
original forbidden-cofactor chart on the original high-end prime of this very slab. -/
theorem line_sound {s : SecondaryGram.Quote} {b : FlexSlab} {p : ℕ}
    (v : Line) (rule : Rule) (pe : LegendreInputs.PrimeEstimates)
    (checked : fits v rule s b=true) (ok : rule.check s b=true) (pMax : p ≤ b.highN)
    (prime : p.Prime) (lower : b.lowN ≤ p) (one : 1 < b.lowN)
    (loglow : (b.lowLog:ℝ) ≤ Real.log p) (loghigh : Real.log p ≤ (b.highLog:ℝ))
    (r1 : 1 < (s.radius:ℝ)) (gp : 0 < (s.floor:ℝ))
    (gramLo : (s.floor:ℝ) ≤ gram (gramSupport (s.radius:ℝ) s.cut))
    (maxlog : Real.log s.radius ≤ (s.logHi:ℝ)) :
    (v.a:ℝ)+v.b*Real.log p ≤ 1+S8Mixed.supported (gramSupport (s.radius:ℝ) s.cut)
      (selbergCoeff (gramSupport (s.radius:ℝ) s.cut)) p := by
  classical
  let T:=gramSupport (s.radius:ℝ) s.cut
  simp only [fits,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at checked
  rcases checked with form0|⟨up,other⟩
  · rw [form0.1,form0.2];simp only [Rat.cast_zero,zero_mul,zero_add]
    have fp : 0 ≤ floorAmp rule s b := by unfold floorAmp;split <;> first | norm_num | exact le_max_left _ _
    exact (Rat.cast_nonneg.mpr fp).trans (floor_sound rule pe ok pMax prime lower one loglow r1 gp gramLo maxlog)
  have top : (v.a:ℝ)+v.b*Real.log p ≤ 1 := by
    have x:=between (a:=(v.a:ℝ)) (b:=(v.b:ℝ)) (c:=1) (d:=0) loglow loghigh
    simp only [zero_mul,add_zero] at x
    apply x
    · simpa [Line.atQ] using ((Rat.cast_le (K:=ℝ)).mpr up.1)
    · simpa [Line.atQ] using ((Rat.cast_le (K:=ℝ)).mpr up.2)
  by_cases member : p∈T
  · have pc : p < s.cut := Nat.cast_lt.mp ((mem_filter.mp member).2.2.2 p
      (Nat.mem_primeFactors.mpr ⟨prime,dvd_rfl,prime.ne_zero⟩))
    have ends := other.resolve_left (by omega)
    let rawLine:=raw rule s b
    have bounded : (v.a:ℝ)+v.b*Real.log p ≤ (rawLine.a:ℝ)+rawLine.b*Real.log p := by
      apply between loglow loghigh
      · simpa [Line.atQ,rawLine] using ((Rat.cast_le (K:=ℝ)).mpr ends.1)
      · simpa [Line.atQ,rawLine] using ((Rat.cast_le (K:=ℝ)).mpr ends.2)
    have pr : (p:ℝ) < s.radius := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp member).1)
    have apos : (1:ℝ) < b.lowN := by exact_mod_cast one
    have ab : (b.lowN:ℝ) ≤ p := Nat.cast_le.mpr lower
    let rho := (b.lowN:ℝ)/(b.lowN-1)
    have den : 0 < (b.lowN:ℝ)-1 := by linarith
    have rho1 : 1 ≤ rho := (le_div_iff₀ den).mpr (by linarith)
    have eq : rho*(b.lowN-1)=b.lowN := div_mul_cancel₀ _ den.ne'
    have ratio : (p:ℝ)/(p-1) ≤ rho := by
      apply (div_le_iff₀ (by linarith)).mpr
      nlinarith only [eq,mul_nonneg (sub_nonneg.mpr rho1) (sub_nonneg.mpr ab)]
    have cf:=RestrictedCofactor.coeff_after_gap (s.radius:ℝ) s.cut p prime r1 pr.le rho s.floor
      ((s.logHi:ℝ)-Real.log p) rule.credit ratio gp gramLo (sub_le_sub_right maxlog _)
      (rule.gap s b pe ok p prime.pos pMax)
    change _ ≤ 1+S8Mixed.supported T (selbergCoeff T) p
    rw [S8Mixed.supported,if_pos member]
    apply bounded.trans
    convert cf using 1 <;> dsimp [rawLine,raw,rho,T] <;> push_cast <;> ring
  · change _ ≤ 1+S8Mixed.supported T (selbergCoeff T) p
    simpa only [S8Mixed.supported,if_neg member,add_zero] using top

#print axioms line_sound
end ClosedCusp.CofactorAffine

-- CofactorResidual

namespace ClosedCusp.CofactorAffine
open LegendreP2.Skeleton LegendreP2.Proofs G25 H25 K2.PhaseSquareA S9Harmonic S8CofactorBin Finset
open S8MixedCell (Cert)

structure Price where
  main : Line
  auxiliary : Line
  ceiling : ℚ

def Price.blend (p : Price) (v : Cert) : Line :=
  ⟨(1-v.alpha)*p.main.a+v.alpha*p.auxiliary.a,(1-v.alpha)*p.main.b+v.alpha*p.auxiliary.b⟩

def Price.check (z : Price) (rules : Rule × Rule) (v : Cert)
    (r : BandRow) (e : AbelStep) (b : FlexSlab) : Bool :=
  fits z.main rules.1 v.big b && fits z.auxiliary rules.2 v.small b &&
  BernsteinResidual.check (z.blend v).a (z.blend v).b (r.tau*r.lo) (curvature r) r.V
    (amplitude r e) z.ceiling b.lowLog b.highLog 6

/-- The actual marked-prime residual may be paid at its correlated affine price while
both rectangular forbidden-cofactor deductions retain their original support. -/
theorem price_sound {r : BandRow} {e : AbelStep} {v : Cert} {b : FlexSlab} {n q p : ℕ}
    (z : Price) (big small : Rule) (pe : LegendreInputs.PrimeEstimates)
    (ok : z.check (big,small) v r e b = true)
    (bg : big.check v.big b=true) (sg : small.check v.small b=true) (pMax : p ≤ b.highN)
    (pm : p ∈ pairSupport (r.kernel n) (gramSupport (v.big.radius:ℝ) v.big.cut) q)
    (a0 : 0 ≤ (v.alpha:ℝ)) (a1 : (v.alpha:ℝ) ≤ 1)
    (one : 1 < b.lowN) (lower : b.lowN ≤ p) (loglow : (b.lowLog:ℝ) ≤ Real.log p)
    (loghigh : Real.log p ≤ (b.highLog:ℝ)) (ell : 0 < (r.tau:ℝ)*r.lo)
    (ell' : (r.tau:ℝ)*r.lo ≤ (r.tau:ℝ)*logX n)
    (r1 : 1 < (v.big.radius:ℝ)) (gp : 0 < (v.big.floor:ℝ))
    (g : (v.big.floor:ℝ) ≤ gram (gramSupport (v.big.radius:ℝ) v.big.cut))
    (lr : Real.log v.big.radius ≤ (v.big.logHi:ℝ))
    (aR : 1 < (v.small.radius:ℝ)) (ap : 0 < (v.small.floor:ℝ))
    (ag : (v.small.floor:ℝ) ≤ gram (gramSupport (v.small.radius:ℝ) v.small.cut))
    (la : Real.log v.small.radius ≤ (v.small.logHi:ℝ))
    (wp : (r.kernel n).w p ≤ (curvature r:ℝ)*(Real.log p/((r.tau:ℝ)*r.lo))^2) :
    S8Mixed.shortfall (r.kernel n) (S8Mixed.blend (gramSupport (v.big.radius:ℝ) v.big.cut)
      (gramSupport (v.small.radius:ℝ) v.small.cut) v.alpha) (amplitude r e) p ≤ (z.ceiling:ℝ) := by
  simp only [Price.check,Bool.and_eq_true] at ok
  obtain ⟨⟨ba,sa⟩,sign⟩:=ok
  have pr := (mem_filter.mp pm).2.1
  have B:=line_sound z.main big pe ba bg pMax pr lower one loglow loghigh r1 gp g lr
  have S:=line_sound z.auxiliary small pe sa sg pMax pr lower one loglow loghigh aR ap ag la
  simp only [S8Mixed.supported,if_pos (mem_filter.mp pm).1] at B
  have cf:=add_le_add (mul_le_mul_of_nonneg_left B (sub_nonneg.mpr a1))
    (mul_le_mul_of_nonneg_left S a0)
  rw [←S8Mixed.singleton] at cf
  have aff : ((z.blend v).a:ℝ)+(z.blend v).b*Real.log p ≤
    1+S8Mixed.blend (gramSupport (v.big.radius:ℝ) v.big.cut)
      (gramSupport (v.small.radius:ℝ) v.small.cut) v.alpha p := by
    apply le_trans (le_of_eq _) cf
    dsimp [Price.blend];push_cast;ring
  have lin : (r.kernel n).w p ≤ Real.log p/((r.tau:ℝ)*r.lo)-r.V := by
    have hh := div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) ell ell'
    change min _ (min (Real.log p/Real.log (Real.exp ((r.tau:ℝ)*logX n)) - _) _) ≤ _
    rw [Real.log_exp]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans (sub_le_sub_right hh _)
  exact BernsteinResidual.sound sign loglow loghigh (by simpa using lin) (by simpa using wp) aff

#print axioms price_sound
end ClosedCusp.CofactorAffine
