import Domains
import S8.RealRows.IndexedCaps
import S8.RealRows.SparseHybrid293
import S8.SumWheel293
import SmoothPrices.UndoWheelList
import Wheel.Shared.P67U2
import Wheel.Shared.P97U2

-- Origin: CoveredWheelBank
namespace ClosedCusp.CoveredWheelBank
open LegendreP2.Skeleton LegendreP2.Proofs H25 H25.WheelDomain H25.WheelTables
open H25.FutureWheel37Sieve QuotientTable K1Next.SmoothPrices.SparseWheel
set_option maxHeartbeats 0

abbrev Ref := ℕ × ℕ × ℕ
abbrev PairRate := ℕ → ℕ → ℕ → ℕ → ℕ

def rate (pair : PairRate) (w : ℕ) (v : Ref) : ℕ :=
  if v.1=0 then SharedP67U2.fee v.2.1+(w-2*v.2.1)
  else if v.1=1 then SharedP97U2.fee v.2.1+(w-2*v.2.1)
  else pair (v.1-2) w v.2.1 v.2.2

def check (pair : PairRate) : List (ℕ × ℕ) → List Ref → Bool
  | [], [] => true
  | e::es, v::vs => decide (rate pair e.1 v ≤ e.2) && check pair es vs
  | _, _ => false

private theorem small {W V : ℕ} (divides : V ∣ W) (F : ℕ → ℕ)
    (proved : ∀ j s, wheelCount V s (2*j) ≤ F j) (s n j : ℕ) :
    wheelCount W s n ≤ F j+(n-2*j) :=
  (count_of_divisor divides s n).trans
    ((PyramidCaps.moveBound V s n (2*j)).trans (Nat.add_le_add_right (proved j s) _))

theorem fromRates (w : WheelDomain) (pair : PairRate)
    (d67 : 7858321551080267055879090 ∣ w.period)
    (d97 : 2305567963945518424753102147331756070 ∣ w.period)
    (known : ∀ k n i j s, wheelCount w.period s n ≤ pair k n i j)
    (es : List (ℕ × ℕ)) (vs : List Ref) (ok : check pair es vs=true) : w.CapTable es := by
  induction es generalizing vs with
  | nil => intro e mem; simp at mem
  | cons e es ih =>
    cases vs with
    | nil => simp [check] at ok
    | cons v vs =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
      intro x mem s
      rcases List.mem_cons.mp mem with eq|rest
      · subst x
        refine le_trans ?_ ok.1
        unfold rate
        split
        · exact small d67 _ SharedP67U2.sound s e.1 v.2.1
        · split
          · exact small d97 _ SharedP97U2.sound s e.1 v.2.1
          · exact known _ _ _ _ _
      · exact ih vs ok.2 x rest s

def pair293 : PairRate := fun _ n i j =>
  SumWheelBounds.cost 624 WheelBank293D64.widths.read WheelBank293D64.counts.read n (i,j)

theorem table293 (es : List (ℕ × ℕ)) (vs : List Ref) (ok : check pair293 es vs=true) :
    SparseTails.p293.wheel.CapTable es := by
  apply fromRates _ _ (by decide +kernel) (by decide +kernel) _ es vs ok
  intro _ n i j s
  apply SumWheelBounds.interval
  intro k size t
  exact WheelBank293D64.bounds [k] (by simp [size])
    (WheelBank293D64.widths.read k,WheelBank293D64.counts.read k) (by simp [indexedCaps]) t

end ClosedCusp.CoveredWheelBank

-- Origin: Covered251Data
namespace ClosedCusp.Covered251Tails
open LegendreP2.Skeleton LegendreP2.Proofs
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelTables
def p251 : PrimeTail where
  cutoff := 251
  primes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]
  prime := by decide +kernel
  coprime := by decide +kernel
  positive := by decide +kernel
  factors := by
    have e : FutureWheel37Sieve.modulus (FutureWheel37Sieve.modulus 2310 [13,17,19]) [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] = ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] : List ℕ).prod := by decide +kernel
    rw [e]; exact factors_of_prime_list _ 251 (by decide +kernel) (by decide +kernel)
end
end ClosedCusp.Covered251Tails

namespace ClosedCusp.Covered251Quotes
noncomputable section
open LegendreP2.Skeleton LegendreP2.Proofs
open H25 H25.WheelDomain H25.WheelTables H25.WheelTables.QuotientTable K1Next.SmoothPrices.SparseWheel
def widths : Packed := ⟨160,32,23,#[4740014202972737375337005260362384440148744725302079020381012069834315435757401731528805405219965543773283704324240826299067656465922610105170091566988801815883989940712216760846581394090596016792989172745461120892933,443148228687154847898327301969790300192295948323944823275766651465151516100869465574639115014266478452448167550380367821878213938446117952048122730300811737253525475390848734380410328461440266749517049328590533850824820,6362822707752297036449652562393238370394363624672281771471836374155450563581291978823424194921478264724535231936275426480789659055815709166921584596732199136289694330379013203788378144985368128042814994848266345408115258,25120351579253493096522787499679238014854968777462536001611881059075929042625503091937283555741512869200696872174306952570834746591045741575981697113996377686434137409498306417117892276731824060894022087940073918373712072,296256742586886581393615815096366930156897483417835988168301612791400797962225467684369947884048726905027975369177758617444913561034828597964939502978766396461798875407758179676569510787999336135803504364492464493773292512]⟩
def counts : Packed := ⟨160,32,20,#[104426078080187573840186487079757622784218678682923429037302297978839438810425399480791210604050402698876999445242918412822429417382461106979574324278790611655617503017550404509882652819458,6744183022581929071505801320015805937967981204764352811661314936237762940834109557347225034128922837334048385650931725386633445301405137453463505000612171647596774056071736509315958147383322,79981670926612700916889970480795426540662940066203182562761646798798580117194727108839260949317347562638498616821096165619608359250047741689580739641768902312276244959795725380966918809192310,288542290488522175165019193655215697680468789868010590740128006685213797643991141034212030490661748372735453745281068653420672438536829380530473848446125646351991564274367581772743053808781739,3141697126427943475798933613405644953477265836555971844868552263530875847770089238440279813923204921610284209334057691266613964402483170006120202476748385641448796665134756732426455489475318791]⟩
def verifyWidth (i : ℕ) := affordable SparseHybrid.stage251 Covered251Tails.p251 (widths.read i,counts.read i)
end
end ClosedCusp.Covered251Quotes

-- Origin: Covered251Widths0
namespace ClosedCusp.Covered251Quotes
open LegendreP2.Skeleton LegendreP2.Proofs
open H25 H25.WheelDomain H25.WheelTables H25.WheelTables.QuotientTable K1Next.SmoothPrices.SparseWheel
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
theorem width0 : Between verifyWidth 0 4 := fromCheck verifyWidth 0 4 (by decide +kernel)
theorem width4 : Between verifyWidth 4 8 := fromCheck verifyWidth 4 4 (by decide +kernel)
theorem width8 : Between verifyWidth 8 12 := fromCheck verifyWidth 8 4 (by decide +kernel)
theorem width12 : Between verifyWidth 12 16 := fromCheck verifyWidth 12 4 (by decide +kernel)
theorem width16 : Between verifyWidth 16 20 := fromCheck verifyWidth 16 4 (by decide +kernel)
theorem checked0 : Between verifyWidth 0 20 := (merge (merge width0 width4) (merge width8 (merge width12 width16)))
end ClosedCusp.Covered251Quotes

-- Origin: LowReverseBank
namespace ClosedCusp.LowReverseBank
open LegendreP2.Skeleton LegendreP2.Proofs H25 H25.WheelDomain H25.WheelTables
open FutureWheel37Sieve QuotientTable K1Next.SmoothPrices.SparseWheel
set_option maxHeartbeats 0
set_option maxRecDepth 250000

def pair (ps : List ℕ) : CoveredWheelBank.PairRate := fun k n i j =>
  if k=0 then CoveredWheelBank.pair293 0 n i j + UndoWheelList.cost (Base.value Base.top2310) ps n
  else SumWheelBounds.cost 20 Covered251Quotes.widths.read Covered251Quotes.counts.read n (i,j)

theorem table (w : WheelDomain) (ps : List ℕ) (d251 : Covered251Tails.p251.wheel.period ∣ w.period)
    (larger : SparseTails.p293.wheel.period ∣ modulus w.period ps)
    (primes : ∀ p∈ps, p.Prime) (cop : coprimeAll w.period ps=true)
    (es : List (ℕ × ℕ)) (refs : List CoveredWheelBank.Ref)
    (ok : CoveredWheelBank.check (pair ps) es refs=true) : w.CapTable es := by
  apply CoveredWheelBank.fromRates _ _ (dvd_trans (by decide +kernel) d251) (dvd_trans (by decide +kernel) d251) _ es refs ok
  intro k n i j s
  by_cases h:k=0
  · simp only [pair,if_pos h]
    have rev := UndoWheelList.chain (A:=2310) (Base.value Base.top2310) (fun s n=>(Base.bound s n).1)
      ps w.period (dvd_trans (by decide +kernel) d251) primes cop s n
    apply rev.trans
    apply Nat.add_le_add_right
    apply (count_of_divisor larger s n).trans
    apply SumWheelBounds.interval
    intro k hk t
    exact WheelBank293D64.bounds [k] (by simp [hk])
      (WheelBank293D64.widths.read k,WheelBank293D64.counts.read k) (by simp [indexedCaps]) t
  · simp only [pair,if_neg h]
    apply (count_of_divisor d251 s n).trans
    apply SumWheelBounds.interval
    intro k hk t
    exact selectedCaps SparseHybrid.stage251_valid Covered251Tails.p251 rfl
      Covered251Quotes.widths Covered251Quotes.counts 20 Covered251Quotes.checked0 [k] (by simp [hk])
      (Covered251Quotes.widths.read k,Covered251Quotes.counts.read k) (by simp [indexedCaps]) t

end ClosedCusp.LowReverseBank

#print axioms ClosedCusp.LowReverseBank.table
