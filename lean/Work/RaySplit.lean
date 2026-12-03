import RaySharp
import LegendreP2.Proofs.H28.RayPlan
import LegendreP2.Proofs.H28.WheelSubrow
namespace K1Tail.Ray
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 Finset Real
set_option maxHeartbeats 0
set_option maxRecDepth 300000
noncomputable section

theorem actual_tail_checks : ∀ i : Fin 4, (rayJob i).model = .pointwise ∧
    (rayJob i).block.steps.all (fun s => ok s (7/4000) 1) = true := by decide +kernel
theorem fee4000 : (r.tau:ℝ)/2*4000*exp (-((7/4000:ℚ):ℝ)*4000) ≤ 1 := by
  change (↑(267/500:ℚ):ℝ)/2*4000*exp (-((7/4000:ℚ):ℝ)*4000) ≤ 1
  apply le_of_lt; norm_num; interval_cert 35 18

def far : BandRow := {r with lo:=4000}
theorem far_price (i : Fin 4) (s : AbelStep) (hs : s∈(rayJob i).block.steps) :
    PrimeHeightJob far (rayJob i) s := by
  obtain ⟨model,check⟩ := actual_tail_checks i
  intro n hn hc q hq hlo
  have hl : (4000:ℝ) ≤ logX n := hc.1
  have rc : r.Contains (logX n) := ⟨by change (950:ℝ)≤_; linarith,hc.2⟩
  have pay := subtotal s (7/4000) 4000 1 (by decide +kernel) (by decide +kernel) (by have hw := fee4000; norm_num at hw ⊢; exact hw)
    (List.all_eq_true.mp check s hs) n q hn rc hl hq hlo
  rw [model]
  change outerCharge r n q ≤ r.unitMass n*s.height/q+0
  simpa only [add_zero] using pay

theorem join2000 (s : AbelStep)
    (head : PrimeHeightJob (wheelSubrow r 950 2000) job950_117 s)
    (d E : ℚ) (hd : 0≤d ∧ 1≤d*2000)
    (endpoint : (r.tau:ℝ)/2*(2000:ℝ)*exp (-(d:ℝ)*2000) ≤ (E:ℝ))
    (chk : ok s d E = true) : PrimeHeightJob r job950_117 s := by
  intro n hn hc q hq hlo
  by_cases small : logX n ≤ 2000
  · have rc : (wheelSubrow r 950 2000).Contains (logX n) :=
      ⟨hc.1,by simpa [wheelSubrow] using small⟩
    exact head n hn rc q hq hlo
  · have p := subtotal s d 2000 E (by decide +kernel) hd endpoint chk n q hn hc (lt_of_not_ge small).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using p

#print axioms far_price
#print axioms join2000
end
end K1Tail.Ray

