import LegendreP2.Proofs.G03.All

/-! G03 acceptance. Compare the elaborated type expressions with the original
declarations and print the transitive axioms of the eight results and their
public helpers. The comparisons take place only in this audit module. -/
namespace LegendreP2.Proofs.G03

open Lean in
run_cmd
  let env ← getEnv
  let pairs := #[
    (``LegendreP2.Skeleton.seam_bounds, ``seam_bounds),
    (``LegendreInputs.finitePrimeChecks, ``finitePrimeChecks),
    (``LegendreInputs.endpointTiers, ``endpointTiers),
    (``LegendreInputs.productCorrection, ``productCorrection),
    (``LegendreInputs.productEstimates, ``productEstimates),
    (``LegendreInputs.globalPrimeCount, ``globalPrimeCount),
    (``LegendreInputs.halfBoxEstimate, ``halfBoxEstimate),
    (``LegendreInputs.derive, ``derive)]
  for (source, result) in pairs do
    let some s := env.find? source | throwError "missing {source}"
    let some r := env.find? result | throwError "missing {result}"
    unless s.type == r.type do throwError "type mismatch at {result}"
    logInfo m!"identical type: {source} = {result}"

#print axioms seam_bounds
#print axioms finitePrimeChecks
#print axioms endpointTiers
#print axioms productCorrection
#print axioms productEstimates
#print axioms globalPrimeCount
#print axioms halfBoxEstimate
#print axioms derive
#print axioms thresholdPrimeCount
#print axioms finiteProductMax
#print axioms finiteProductRatio
#print axioms finiteProductUpper
#print axioms finiteProductLower
#print axioms primesLE_eq
#print axioms primesLT_eq
#print axioms primeH_eq
#print axioms Hleft_eq
#print axioms V_eq
#print axioms mertensConstant_eq
#print axioms error_eq
#print axioms productNorm_eq
#print axioms reciprocalBound_iff
#print axioms dusart56_iff
#print axioms endpointBudget_iff
#print axioms productUpper_iff
#print axioms productLower_iff
#print axioms dimension_iff
#print axioms countUpper_iff
#print axioms gamma_lower
#print axioms gamma_upper
#print axioms mertens_bounds
#print axioms finiteRecip
#print axioms joinPrimeCount
#print axioms primeCount69632

end LegendreP2.Proofs.G03
