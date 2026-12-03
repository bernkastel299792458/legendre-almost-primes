import Wheel23
import Wheel24
import Wheel25
import Wheel26
import Wheel27
import Wheel28
import Wheel29
import Wheel30
import Wheel31
import Wheel32
import Wheel33
import Wheel34
import Wheel35
import Wheel36
import Wheel37
import WheelIndex

namespace LegendreP2.Proofs.H25.WheelAssembly
open LegendreP2.Proofs.G25
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
def paidBatch : (i : Fin 38) → PaidBatch i
  | ⟨23,_⟩ => Wheel23.batch
  | ⟨24,_⟩ => Wheel24.batch
  | ⟨25,_⟩ => Wheel25.batch
  | ⟨26,_⟩ => Wheel26.batch
  | ⟨27,_⟩ => Wheel27.batch
  | ⟨28,_⟩ => Wheel28.batch
  | ⟨29,_⟩ => Wheel29.batch
  | ⟨30,_⟩ => Wheel30.batch
  | ⟨31,_⟩ => Wheel31.batch
  | ⟨32,_⟩ => Wheel32.batch
  | ⟨33,_⟩ => Wheel33.batch
  | ⟨34,_⟩ => Wheel34.batch
  | ⟨35,_⟩ => Wheel35.batch
  | ⟨36,_⟩ => Wheel36.batch
  | ⟨37,_⟩ => Wheel37.batch
  | _ => ⟨∅, by simp⟩

theorem covered23 : (remainingWheel 23).toFinset = (paidBatch 23).indices := by
  have slots : remainingWheel 23 = Wheel23.slots := by decide +kernel
  exact (congrArg List.toFinset slots).trans Wheel23.slots_eq
theorem covered24 : (remainingWheel 24).toFinset = (paidBatch 24).indices := by
  have slots : remainingWheel 24 = Wheel24.slots := by decide +kernel
  exact (congrArg List.toFinset slots).trans Wheel24.slots_eq
theorem covered25 : (remainingWheel 25).toFinset = (paidBatch 25).indices := by
  have slots : remainingWheel 25 = Wheel25.slots := by decide +kernel
  exact (congrArg List.toFinset slots).trans Wheel25.slots_eq
theorem covered26 : (remainingWheel 26).toFinset = (paidBatch 26).indices := by
  have slots : remainingWheel 26 = Wheel26.slots := by decide +kernel
  exact (congrArg List.toFinset slots).trans Wheel26.slots_eq
theorem covered27 : (remainingWheel 27).toFinset = (paidBatch 27).indices := by
  have slots : remainingWheel 27 = Wheel27.slots := by decide +kernel
  exact (congrArg List.toFinset slots).trans Wheel27.slots_eq
theorem covered28 : (remainingWheel 28).toFinset = (paidBatch 28).indices := by
  have slots : remainingWheel 28 = Wheel28.slots := by decide +kernel
  exact (congrArg List.toFinset slots).trans Wheel28.slots_eq
theorem covered29 : (remainingWheel 29).toFinset = (paidBatch 29).indices := checked29
theorem covered30 : (remainingWheel 30).toFinset = (paidBatch 30).indices := checked30
theorem covered31 : (remainingWheel 31).toFinset = (paidBatch 31).indices := by
  have slots : remainingWheel 31 = Wheel31.slots := by decide +kernel
  exact (congrArg List.toFinset slots).trans Wheel31.slots_eq
theorem covered32 : (remainingWheel 32).toFinset = (paidBatch 32).indices := by
  have slots : remainingWheel 32 = Wheel32.slots := by decide +kernel
  exact (congrArg List.toFinset slots).trans Wheel32.slots_eq
theorem covered33 : (remainingWheel 33).toFinset = (paidBatch 33).indices := by
  have slots : remainingWheel 33 = Wheel33.slots := by decide +kernel
  exact (congrArg List.toFinset slots).trans Wheel33.slots_eq
theorem covered34 : (remainingWheel 34).toFinset = (paidBatch 34).indices := by
  have slots : remainingWheel 34 = Wheel34.slots := by decide +kernel
  exact (congrArg List.toFinset slots).trans Wheel34.slots_eq
theorem covered35 : (remainingWheel 35).toFinset = (paidBatch 35).indices := by
  have slots : remainingWheel 35 = Wheel35.slots := by decide +kernel
  exact (congrArg List.toFinset slots).trans Wheel35.slots_eq
theorem covered36 : (remainingWheel 36).toFinset = (paidBatch 36).indices := by
  have slots : remainingWheel 36 = Wheel36.slots := by decide +kernel
  exact (congrArg List.toFinset slots).trans Wheel36.slots_eq
theorem covered37 : (remainingWheel 37).toFinset = (paidBatch 37).indices := by
  have slots : remainingWheel 37 = Wheel37.slots := by decide +kernel
  exact (congrArg List.toFinset slots).trans Wheel37.slots_eq
end LegendreP2.Proofs.H25.WheelAssembly
