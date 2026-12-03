import RayOddActual
namespace K1Next.Wide.RayOdd.Census
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def job (i : ℕ) := Ray.terminalPlan.jobs[i]?.getD job565_0
structure Entry where
  idx : ℕ
  lev : ℚ
  cut : ℚ
  k : ℚ
  outer : Bool
def rows : List Entry := [
⟨0,3455/4272,93/500,27277/380000,false⟩,
⟨1,34363/42720,3/16,269977/3800000,false⟩,
⟨2,2161/2670,31/160,34823/475000,false⟩,
⟨3,11463/14240,1/5,275791/3800000,false⟩,
⟨4,17141/21360,33/160,137639/1900000,false⟩,
⟨5,6835/8544,17/80,54953/760000,false⟩,
⟨6,8497/10680,7/32,67993/950000,false⟩,
⟨78,3611/10680,19/200,45761/950000,true⟩,
⟨79,4779/14240,19/200,189637/3800000,true⟩,
⟨80,1423/4272,19/200,19623/380000,true⟩,
⟨81,4681/14240,19/200,202063/3800000,true⟩,
⟨82,871/2670,19/200,13041/237500,true⟩,
⟨83,13829/42720,19/200,215249/3800000,true⟩,
⟨84,6821/21360,19/200,110541/1900000,true⟩,
⟨85,2707/8544,19/200,9107/152000,true⟩,
⟨86,1119/3560,19/200,58567/950000,true⟩]
theorem checked : rows.all (fun v=>shape Ray.r (job v.idx) v.lev v.cut v.k v.outer)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (m : v∈rows) (n : ℕ) (hn : 1≤n)
    (hc : Ray.r.Contains (logX n)) (ht : 4300≤logX n) : (job v.idx).model.paysOscillation Ray.r n (job v.idx).block :=
  oscillation Ray.r (job v.idx) v.lev v.cut v.k v.outer pe (by decide +kernel) Ray.degree
    (List.all_eq_true.mp checked v m) n hn hc ht
#print axioms paid
end
end K1Next.Wide.RayOdd.Census
