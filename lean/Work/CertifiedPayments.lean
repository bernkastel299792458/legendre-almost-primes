import S9Remainder
import Linear24252627Join
import AllWheel
import WeightedJoin30
import S9High.Known
import S9High.RestrictedPayments
import S9High.AbelBank
import Row24A
import Row25A
import Row26A
import Row27A
import Row28A
import Row29A
import Row31A
import Row32A
import Row33A
import Row34A
import Row35A
import Row36A
import Row38A
namespace S9Work
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25

abbrev wheels := H25.WheelAssembly.paidBatch

def pairs (i : Fin 38) : H25.PaidBatch i :=
  H25.PaidBatch.ofList (S9Pairs.Linear24252627.combined.filter (fun p => decide (p.1 = i))) Prod.snd (by
    rintro ⟨k,j⟩ hj
    obtain ⟨mem,eq⟩ := List.mem_filter.mp hj
    have h : k = i := of_decide_eq_true eq
    subst k
    exact S9Pairs.Linear24252627.paidCombined i j mem)

def higher (i : Fin 38) : H25.PaidBatch i :=
  H25.PaidBatch.ofList (S9Higher.slots.filter (fun p => decide (p.1 = i))) Prod.snd (by
    rintro ⟨k,j⟩ hj
    obtain ⟨mem,eq⟩ := List.mem_filter.mp hj
    have h : k = i := of_decide_eq_true eq
    subst k
    exact S9Higher.paid i j mem)

def squares : (i : Fin 38) → H25.PaidBatch i
  | ⟨29,_⟩ => H25.PaidBatch.ofList S9Pairs.WeightedRow30.slots id S9Pairs.WeightedRow30.paid
  | ⟨23,_⟩ => H25.PaidBatch.ofList S7.Row24A.slots id S7.Row24A.paid
  | ⟨24,_⟩ => H25.PaidBatch.ofList S7.Row25A.slots id S7.Row25A.paid
  | ⟨25,_⟩ => H25.PaidBatch.ofList S7.Row26A.slots id S7.Row26A.paid
  | ⟨26,_⟩ => H25.PaidBatch.ofList S7.Row27A.slots id S7.Row27A.paid
  | ⟨27,_⟩ => H25.PaidBatch.ofList S7.Row28A.slots id S7.Row28A.paid
  | ⟨28,_⟩ => H25.PaidBatch.ofList S7.Row29A.slots id S7.Row29A.paid
  | ⟨30,_⟩ => H25.PaidBatch.ofList S7.Row31A.slots id S7.Row31A.paid
  | ⟨31,_⟩ => H25.PaidBatch.ofList S7.Row32A.slots id S7.Row32A.paid
  | ⟨32,_⟩ => H25.PaidBatch.ofList S7.Row33A.slots id S7.Row33A.paid
  | ⟨33,_⟩ => H25.PaidBatch.ofList S7.Row34A.slots id S7.Row34A.paid
  | ⟨34,_⟩ => H25.PaidBatch.ofList S7.Row35A.slots id S7.Row35A.paid
  | ⟨35,_⟩ => H25.PaidBatch.ofList S7.Row36A.slots id S7.Row36A.paid
  | ⟨37,_⟩ => H25.PaidBatch.ofList S7.Row38A.slots id S7.Row38A.paid
  | _ => ⟨∅, by simp⟩

def known (i : Fin 38) : H25.PaidBatch i :=
  (((((wheels i).merge (squares i)).merge (pairs i)).merge (higher i)).merge (S9RestrictedCert.batch i)).merge (S9AbelCert.batch i)

def missing (i : Fin 38) := remaining (revision i) (known i)
end S9Work
