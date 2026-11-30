import LegendreP2.Proofs.H25.Join
import LegendreP2.Proofs.H25.Row38
import LegendreP2.Proofs.H25.Row37
import LegendreP2.Proofs.H25.Row36
import LegendreP2.Proofs.H25.Row35
import LegendreP2.Proofs.H25.Row34
import LegendreP2.Proofs.H25.Row33
import LegendreP2.Proofs.H25.Row32
import LegendreP2.Proofs.H25.Row31
import LegendreP2.Proofs.H25.Row30
import LegendreP2.Proofs.H25.Row29
import LegendreP2.Proofs.H25.Row28
import LegendreP2.Proofs.H25.Row27
import LegendreP2.Proofs.H25.Row26
import LegendreP2.Proofs.H25.Row25
import LegendreP2.Proofs.H25.Row24
import LegendreP2.Proofs.H25.Row23
import LegendreP2.Proofs.H25.Row22
import LegendreP2.Proofs.H25.Row21
import LegendreP2.Proofs.H25.Row20
import LegendreP2.Proofs.H25.Row19
import LegendreP2.Proofs.H25.Row18
import LegendreP2.Proofs.H25.Row17
import LegendreP2.Proofs.H25.Refined2310Row38

/-! S9 §5. All registered H25 rows on the original L9 statement. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25

def checkedRows (i : Fin 38) : PaidBatch i :=
  match i with
  | ⟨37, _⟩ => Refined2310Row38.known
  | ⟨36, _⟩ => Row37.known
  | ⟨35, _⟩ => Row36.known
  | ⟨34, _⟩ => Row35.known
  | ⟨33, _⟩ => Row34.known
  | ⟨32, _⟩ => Row33.known
  | ⟨31, _⟩ => Row32.known
  | ⟨30, _⟩ => Row31.known
  | ⟨29, _⟩ => Row30.known
  | ⟨28, _⟩ => Row29.known
  | ⟨27, _⟩ => Row28.known
  | ⟨26, _⟩ => Row27.known
  | ⟨25, _⟩ => Row26.known
  | ⟨24, _⟩ => Row25.known
  | ⟨23, _⟩ => Row24.known
  | ⟨22, _⟩ => Row23.known
  | ⟨21, _⟩ => Row22.known
  | ⟨20, _⟩ => Row21.known
  | ⟨19, _⟩ => Row20.known
  | ⟨18, _⟩ => Row19.known
  | ⟨17, _⟩ => Row18.known
  | ⟨16, _⟩ => Row17.known
  | _ => ⟨∅, by simp⟩

theorem checkedLowOuterReceipts
    (rest : ∀ i j, j < (packedRow i).codes.length → j ∉ (checkedRows i).indices → PaidIndex i j) :
    type_of% LegendreP2.Skeleton.lowOuterReceipts :=
  lowOuterReceipts (fun i j => j ∈ (checkedRows i).indices) (fun i => (checkedRows i).paid) rest

end LegendreP2.Proofs.H25
