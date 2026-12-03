import LegendreP2.Proofs.H28.FreqK65536
import LegendreP2.Proofs.H28.FreqKSet00
import LegendreP2.Proofs.H28.FreqKSet01
import LegendreP2.Proofs.H28.FreqKSet02
import LegendreP2.Proofs.H28.FreqK134217728

/-! Verified hard-frequency tariff lookup for the S7-00 odd blocks. -/
namespace LegendreP2.Proofs.H28
open Finset

structure MomentCertificate (k : ℕ) where
  cap : FrequencyPower → ℕ
  bound : ∀ p, ∑ i ∈ Icc 1 k, gridTerm p k i ≤ (cap p:ℝ)/feeScale

def certifiedOrder (k : ℕ) : Option (MomentCertificate k) :=
  if h : k = 65536 then some ⟨caps65536, by subst k; exact moments65536⟩ else
  if h : k = 262144 then some ⟨caps262144, by subst k; exact moments262144⟩ else
  if h : k = 1048576 then some ⟨caps1048576, by subst k; exact moments1048576⟩ else
  if h : k = 2097152 then some ⟨caps2097152, by subst k; exact moments2097152⟩ else
  if h : k = 4194304 then some ⟨caps4194304, by subst k; exact moments4194304⟩ else
  if h : k = 8388608 then some ⟨caps8388608, by subst k; exact moments8388608⟩ else
  if h : k = 16777216 then some ⟨caps16777216, by subst k; exact moments16777216⟩ else
  if h : k = 33554432 then some ⟨caps33554432, by subst k; exact moments33554432⟩ else
  if h : k = 67108864 then some ⟨caps67108864, by subst k; exact moments67108864⟩ else
  if h : k = 134217728 then some ⟨caps134217728, by subst k; exact moments134217728⟩ else
  none

end LegendreP2.Proofs.H28
