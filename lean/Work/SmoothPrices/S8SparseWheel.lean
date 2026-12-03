import Wheel.PeriodicQuotients
import SmoothPrices.S8PeriodBase

namespace K1Next.SmoothPrices.SparseWheel
open LegendreP2.Skeleton LegendreP2.Proofs H25 H25.WheelTables
open H25.FutureWheel37Sieve H25.FutureWheel37Scaled QuotientTable

structure Stage where
  modulus : ℕ
  upper : ℕ → ℕ
  lower : ℕ → ℕ

def Valid (a : Stage) := ∀ n s, wheelCount a.modulus s n ≤ a.upper n ∧ a.lower n ≤ wheelCount a.modulus s n

def start : Stage := ⟨2310,Base.value Base.top2310,Base.value Base.bottom2310⟩
theorem start_valid : Valid start := fun n s=>Base.bound s n

def push (a : Stage) (p : ℕ) : Stage :=
  ⟨p*a.modulus,
   fun n=>a.upper n - a.lower (n/p),
   fun n=>if n<p then 0 else a.lower n - a.upper (n/p + if n%p=0 then 0 else 1)⟩

theorem push_valid {a : Stage} (valid : Valid a) {p:ℕ} (pp : p.Prime) (cp : p.Coprime a.modulus) :
    Valid (push a p) := by
  intro n s
  have base := valid n s
  have split := (buchstab pp cp s n).2
  have widths := ceilq_range pp.pos s (n/p) (n%p) (Nat.mod_lt _ pp.pos)
  rw [Nat.div_add_mod] at widths
  let beginAt := ceilq p s 0
  let width := ceilq p s n - beginAt
  have lower := (valid (n/p) beginAt).2.trans (wc_mono a.modulus beginAt widths.1)
  let roof := n/p + if n%p=0 then 0 else 1
  have upper := (wc_mono a.modulus beginAt widths.2).trans (valid roof beginAt).1
  change wheelCount (p*a.modulus) s n ≤ a.upper n - a.lower (n/p) ∧
    (if n<p then 0 else a.lower n - a.upper roof) ≤ wheelCount (p*a.modulus) s n
  change a.lower (n/p) ≤ wheelCount a.modulus (ceilq p s 0) (ceilq p s n - ceilq p s 0) at lower
  change wheelCount a.modulus (ceilq p s 0) (ceilq p s n - ceilq p s 0) ≤ a.upper roof at upper
  constructor
  · omega
  · split <;> omega

/-- Apply certified bounds for all translations of short widths at level 19. -/
def tight19 (a : Stage) : Stage :=
  ⟨a.modulus,fun n=>if n<Base.top19.size then min (a.upper n) (Base.top19.read n) else a.upper n,
   fun n=>max (a.lower n) (Base.bottom19.read n)⟩

theorem tight19_valid {a : Stage} (valid : Valid a) (same : a.modulus=modulus 2310 [13,17,19]) :
    Valid (tight19 a) := by
  intro n s
  have src := valid n s
  constructor
  · change wheelCount a.modulus s n ≤ (if n<Base.top19.size then min (a.upper n) (Base.top19.read n) else a.upper n)
    split
    · rename_i low; exact le_min src.1 (by rw [same];exact top19_bound n low s)
    · exact src.1
  · change max (a.lower n) (Base.bottom19.read n) ≤ wheelCount a.modulus s n
    exact max_le src.2 (by rw [same];exact bottom19_bound n s)

def stage19 := tight19 (push (push (push start 13) 17) 19)
theorem stage19_valid : Valid stage19 :=
  tight19_valid (push_valid (push_valid (push_valid start_valid (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) rfl

def run (primes : List ℕ) (a : Stage) : Stage := primes.foldl push a

theorem run_valid (ps : List ℕ) (a : Stage) (valid : Valid a) (prime : ∀p∈ps,p.Prime)
    (cop : coprimeAll a.modulus ps=true) : Valid (run ps a) := by
  induction ps generalizing a with
  | nil => exact valid
  | cons p ps ih =>
    simp only [coprimeAll,Bool.and_eq_true] at cop
    exact ih (push a p) (push_valid valid (prime p List.mem_cons_self) (Nat.eq_of_beq_eq_true cop.1))
      (fun q h=>prime q (List.mem_cons_of_mem _ h)) cop.2

theorem modulus_run (ps : List ℕ) (a : Stage) :
    (run ps a).modulus = modulus a.modulus ps := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => exact ih (push a p)

abbrev stage (P : PrimeTail) := run P.primes stage19

theorem capTable (P : PrimeTail) (qs : List (ℕ×ℕ))
    (checked : qs.all (fun q=>decide ((stage P).upper q.1≤q.2))=true) : P.wheel.CapTable qs := by
  have v := run_valid P.primes stage19 stage19_valid P.prime P.coprime
  have e : (stage P).modulus=P.wheel.period := modulus_run _ _
  intro q h s
  exact e ▸ ((v q.1 s).1.trans (of_decide_eq_true (List.all_eq_true.mp checked q h)))

#print axioms push_valid
#print axioms capTable
end K1Next.SmoothPrices.SparseWheel
