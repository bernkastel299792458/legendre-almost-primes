import SmoothPrices.MainPrice
namespace K1Next.SmoothPrices
open LegendreP2.Skeleton LegendreP2.Proofs G28 Q7
noncomputable section
set_option maxHeartbeats 0

def OddMainBill (r : BandRow) (s : AbelStep) (lev cut m : ℚ) := OnRow r fun n =>
  ∀ q∈LegendreInputs.primesLT (r.cut n s.hi), r.cut n s.lo ≤ (q:ℝ) →
    ((r.kernel n).W-(r.kernel n).w q)*(((1-(r.delta:ℝ))*(2*n)/(2*(q:ℝ)))*
      tagMean hybridC 463181 (r.cut n cut) (fun t=>densityMain .upper (oddPrimes (r.cut n cut)) t (r.cut n lev))) ≤ 
      r.unitMass n*m/q

theorem oddMainBill (pe : LegendreInputs.PrimeEstimates) {r : BandRow} {hi : ℚ}
    (row : rowOK r hi) (a : r.Admissible) (v : OnRow r fun n=>(r.kernel n).Valid)
    (s : AbelStep) (lev cut c m : ℚ) (cut0 : 0<cut) (large : 261/20 ≤ r.tau*r.lo*cut)
    (quote : K1Next.Wide.OddFees.query (lev/cut) c) (s0 : 0 ≤ s.lo)
    (nonneg : 0 ≤ Odd.mainPrice lev cut c) (budget : oddAmplitude r s.lo*Odd.mainPrice lev cut c ≤ m) :
    OddMainBill r s lev cut m := by
  intro n hn hc q hq lo
  let D := tagMean hybridC 463181 (r.cut n cut) (fun t=>densityMain .upper (oddPrimes (r.cut n cut)) t (r.cut n lev))
  have density := Odd.mainRate pe r a lev cut c cut0 large quote n hn hc
  have rate : ((r.tau:ℝ)*logX n)*(D/2) ≤ Odd.mainPrice lev cut c := by
    change ((r.tau:ℝ)*logX n)/2*D ≤ _ at density
    linarith only [density]
  have h := normalized (C:=(r.kernel n).W-(r.kernel n).w q) (m:=m) (q:=q) (facts row hn hc) (sub_nonneg.mpr (min_le_left _ _))
    (amplitude_le r n q s (v n hn hc) (G22.mem_primesLT_iff.mp hq).1.pos s0 lo)
    (Rat.cast_nonneg.mpr nonneg) rate (by exact_mod_cast budget)
  change ((r.kernel n).W-(r.kernel n).w q)*(((1-(r.delta:ℝ))*(2*n)/(2*(q:ℝ)))*D) ≤ _
  convert h using 1 <;> ring

theorem oddNoPair {r : BandRow} (s : AbelStep) (lev cut : ℚ)
    (v : OnRow r fun n=>(r.kernel n).Valid) (small : min cut (lev/3) ≤ r.a)
    (bill : OddMainBill r s lev cut s.height) : G28.OddTariff r s lev cut := by
  intro n hn hc q hq lo
  let k := r.kernel n
  have cutoff : r.cut n (min cut (lev/3)) ≤ k.z :=
    Real.rpow_le_rpow_of_exponent_le (v n hn hc).base.le (Rat.cast_le.mpr small)
  have eq : oddRemainingMarks k q (r.cut n (min cut (lev/3)))=(fun _=>0) :=
    funext fun b=>oddMarks_zero k q b _ cutoff
  have zero : quotientTotal r n q (oddRemainingMarks k q (r.cut n (min cut (lev/3))))=0 := by
    simp [eq,quotientTotal,weightedTotal]
  dsimp only
  rw [show quotientTotal r n q (oddRemainingMarks (r.kernel n) q (r.cut n (min cut (lev/3)))) = 0 from zero,add_zero]
  exact bill n hn hc q hq lo
#print axioms oddMainBill
#print axioms oddNoPair
end
end K1Next.SmoothPrices
