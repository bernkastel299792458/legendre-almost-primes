import RepriceData
import S8WheelTransfer
import CapsGroup109
import CapsGroup113
import CapsGroup127
namespace ClosedCusp.Reprice
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def n92_5 := job226_92.block.steps[5]
private def n92_5bounds : List (ℕ × ℕ) := [(90,21)]
private def n92_5step : AbelStep := {n92_5 with height:=(752951/1000000)}
theorem n92_5paid : PrimeHeightJob Block16.row job226_92 (bump n92_5) := by
  have identity : bump n92_5 = n92_5step := by
    have h : (bump n92_5).height = n92_5step.height := by decide +kernel
    simp only [bump,n92_5step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n92_5bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=n92_5bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab (.slab (.slab (.slab (.slab (.slab (.cut .leaf (.slab .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def n93_0 := job226_93.block.steps[0]
private def n93_0bounds : List (ℕ × ℕ) := [(90,21)]
private def n93_0step : AbelStep := {n93_0 with height:=(2403/3125)}
theorem n93_0paid : PrimeHeightJob Block16.row job226_93 (bump n93_0) := by
  have identity : bump n93_0 = n93_0step := by
    have h : (bump n93_0).height = n93_0step.height := by decide +kernel
    simp only [bump,n93_0step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n93_0bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=n93_0bounds) (fun c h => Caps109u1.sound c (sub h)) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab (.cut .leaf (.slab (.cut .leaf .leaf) .leaf)) .leaf)) .leaf)) .leaf)) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def n93_1 := job226_93.block.steps[1]
private def n93_1bounds : List (ℕ × ℕ) := [(90,21)]
private def n93_1step : AbelStep := {n93_1 with height:=(785183/1000000)}
theorem n93_1paid : PrimeHeightJob Block16.row job226_93 (bump n93_1) := by
  have identity : bump n93_1 = n93_1step := by
    have h : (bump n93_1).height = n93_1step.height := by decide +kernel
    simp only [bump,n93_1step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n93_1bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=n93_1bounds) (fun c h => Caps109u1.sound c (sub h)) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab (.cut .leaf (.slab (.cut .leaf (.slab .leaf .leaf)) .leaf)) .leaf)) .leaf)) .leaf)) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def n93_2 := job226_93.block.steps[2]
private def n93_2bounds : List (ℕ × ℕ) := [(90,21)]
private def n93_2step : AbelStep := {n93_2 with height:=(801667/1000000)}
theorem n93_2paid : PrimeHeightJob Block16.row job226_93 (bump n93_2) := by
  have identity : bump n93_2 = n93_2step := by
    have h : (bump n93_2).height = n93_2step.height := by decide +kernel
    simp only [bump,n93_2step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n93_2bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=n93_2bounds) (fun c h => Caps109u1.sound c (sub h)) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab (.cut .leaf (.slab (.cut .leaf .leaf) .leaf)) .leaf)) .leaf)) .leaf)) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def n100_2 := job226_100.block.steps[2]
private def n100_2bounds : List (ℕ × ℕ) := [(22,7)]
private def n100_2step : AbelStep := {n100_2 with height:=(414519/1000000)}
theorem n100_2paid : PrimeHeightJob Block16.row job226_100 (bump n100_2) := by
  have identity : bump n100_2 = n100_2step := by
    have h : (bump n100_2).height = n100_2step.height := by decide +kernel
    simp only [bump,n100_2step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n100_2bounds.Sublist Caps127u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p127.wheel) (blocks:=n100_2bounds) (fun c h => Caps127u1.sound c (sub h)) (.cut (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) .leaf) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf)) (.cut .leaf .leaf))) (.cut (.slab (.cut (.slab (.cut (.slab .leaf .leaf) (.slab (.cut .leaf .leaf) .leaf)) .leaf) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf))) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab (.cut .leaf .leaf) .leaf)) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut .leaf (.slab .leaf .leaf)) .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf)) (.cut .leaf .leaf))) (.cut .leaf .leaf))) (.cut .leaf (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
def n100_3 := job226_100.block.steps[3]
private def n100_3bounds : List (ℕ × ℕ) := [(22,7)]
private def n100_3step : AbelStep := {n100_3 with height:=(52067/125000)}
theorem n100_3paid : PrimeHeightJob Block16.row job226_100 (bump n100_3) := by
  have identity : bump n100_3 = n100_3step := by
    have h : (bump n100_3).height = n100_3step.height := by decide +kernel
    simp only [bump,n100_3step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n100_3bounds.Sublist Caps127u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p127.wheel) (blocks:=n100_3bounds) (fun c h => Caps127u1.sound c (sub h)) (.cut (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf)) (.cut .leaf .leaf))) (.cut (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf)) (.cut .leaf .leaf))) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf)) (.cut .leaf .leaf))) (.cut .leaf .leaf))) (.cut .leaf (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
def n101_4 := job226_101.block.steps[4]
private def n101_4bounds : List (ℕ × ℕ) := [(22,7)]
private def n101_4step : AbelStep := {n101_4 with height:=(419887/1000000)}
theorem n101_4paid : PrimeHeightJob Block16.row job226_101 (bump n101_4) := by
  have identity : bump n101_4 = n101_4step := by
    have h : (bump n101_4).height = n101_4step.height := by decide +kernel
    simp only [bump,n101_4step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n101_4bounds.Sublist Caps127u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p127.wheel) (blocks:=n101_4bounds) (fun c h => Caps127u1.sound c (sub h)) (.cut (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf))) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf))) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf))) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf))) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf))) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf))) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf)) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf)) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.cut (.slab (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf) (.slab (.cut (.slab .leaf .leaf) .leaf) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf))) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf))) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
def n102_0 := job226_102.block.steps[0]
private def n102_0bounds : List (ℕ × ℕ) := [(22,7)]
private def n102_0step : AbelStep := {n102_0 with height:=(419393/1000000)}
theorem n102_0paid : PrimeHeightJob Block16.row job226_102 (bump n102_0) := by
  have identity : bump n102_0 = n102_0step := by
    have h : (bump n102_0).height = n102_0step.height := by decide +kernel
    simp only [bump,n102_0step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n102_0bounds.Sublist Caps127u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p127.wheel) (blocks:=n102_0bounds) (fun c h => Caps127u1.sound c (sub h)) (.slab (.slab (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf))) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.cut .leaf .leaf) .leaf)) (.slab .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def n102_1 := job226_102.block.steps[1]
private def n102_1bounds : List (ℕ × ℕ) := [(22,7)]
private def n102_1step : AbelStep := {n102_1 with height:=(83887/200000)}
theorem n102_1paid : PrimeHeightJob Block16.row job226_102 (bump n102_1) := by
  have identity : bump n102_1 = n102_1step := by
    have h : (bump n102_1).height = n102_1step.height := by decide +kernel
    simp only [bump,n102_1step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n102_1bounds.Sublist Caps127u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p127.wheel) (blocks:=n102_1bounds) (fun c h => Caps127u1.sound c (sub h)) (.cut (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) .leaf)) (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf))) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.cut (.slab (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf)) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf))) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) .leaf)))) _ _ rfl (by decide +kernel) (by decide +kernel)
def n103_2 := job226_103.block.steps[2]
private def n103_2bounds : List (ℕ × ℕ) := [(14,5)]
private def n103_2step : AbelStep := {n103_2 with height:=(143469/500000)}
theorem n103_2paid : PrimeHeightJob Block16.row job226_103 (bump n103_2) := by
  have identity : bump n103_2 = n103_2step := by
    have h : (bump n103_2).height = n103_2step.height := by decide +kernel
    simp only [bump,n103_2step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n103_2bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=n103_2bounds) (fun c h => Caps109u1.sound c (sub h)) (.cut (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf)) (.slab (.cut (.slab .leaf .leaf) .leaf) .leaf)) (.cut (.slab .leaf .leaf) .leaf)) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf))) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab .leaf .leaf))) (.slab (.cut (.slab (.cut (.slab .leaf .leaf) .leaf) .leaf) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf))) (.cut (.slab (.cut (.slab .leaf .leaf) .leaf) (.cut .leaf .leaf)) (.slab (.cut .leaf .leaf) .leaf))) _ _ rfl (by decide +kernel) (by decide +kernel)
def n103_3 := job226_103.block.steps[3]
private def n103_3bounds : List (ℕ × ℕ) := [(12,4), (14,5)]
private def n103_3step : AbelStep := {n103_3 with height:=(56551/200000)}
theorem n103_3paid : PrimeHeightJob Block16.row job226_103 (bump n103_3) := by
  have identity : bump n103_3 = n103_3step := by
    have h : (bump n103_3).height = n103_3step.height := by decide +kernel
    simp only [bump,n103_3step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n103_3bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=n103_3bounds) (fun c h => Caps109u1.sound c (sub h)) (.cut (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf)) (.slab (.cut .leaf .leaf) .leaf)) (.cut (.slab .leaf .leaf) .leaf)) (.slab (.cut (.slab .leaf .leaf) .leaf) (.cut .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf))) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab .leaf .leaf))) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab .leaf .leaf)) (.cut .leaf .leaf))) (.cut (.slab (.cut .leaf .leaf) .leaf) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def n103_4 := job226_103.block.steps[4]
private def n103_4bounds : List (ℕ × ℕ) := [(12,4), (14,5)]
private def n103_4step : AbelStep := {n103_4 with height:=(27571/100000)}
theorem n103_4paid : PrimeHeightJob Block16.row job226_103 (bump n103_4) := by
  have identity : bump n103_4 = n103_4step := by
    have h : (bump n103_4).height = n103_4step.height := by decide +kernel
    simp only [bump,n103_4step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n103_4bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=n103_4bounds) (fun c h => Caps109u1.sound c (sub h)) (.cut (.slab .leaf (.cut (.slab .leaf (.cut (.slab (.cut (.slab (.cut (.slab .leaf .leaf) .leaf) (.cut .leaf .leaf)) .leaf) (.cut (.slab .leaf .leaf) .leaf)) .leaf)) .leaf)) .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def n105_0 := job226_105.block.steps[0]
private def n105_0bounds : List (ℕ × ℕ) := [(12,4)]
private def n105_0step : AbelStep := {n105_0 with height:=(193237/1000000)}
theorem n105_0paid : PrimeHeightJob Block16.row job226_105 (bump n105_0) := by
  have identity : bump n105_0 = n105_0step := by
    have h : (bump n105_0).height = n105_0step.height := by decide +kernel
    simp only [bump,n105_0step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n105_0bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=n105_0bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab .leaf .leaf) .leaf) (.cut .leaf .leaf)) (.slab .leaf .leaf)) (.cut (.slab .leaf .leaf) .leaf)) (.slab .leaf .leaf)) (.cut (.slab .leaf .leaf) .leaf)) (.slab (.cut .leaf .leaf) .leaf)) (.cut (.slab (.cut .leaf .leaf) .leaf) .leaf)) (.slab (.cut .leaf .leaf) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def n105_3 := job226_105.block.steps[3]
private def n105_3bounds : List (ℕ × ℕ) := [(12,4)]
private def n105_3step : AbelStep := {n105_3 with height:=(174957/1000000)}
theorem n105_3paid : PrimeHeightJob Block16.row job226_105 (bump n105_3) := by
  have identity : bump n105_3 = n105_3step := by
    have h : (bump n105_3).height = n105_3step.height := by decide +kernel
    simp only [bump,n105_3step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n105_3bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=n105_3bounds) (fun c h => Caps109u1.sound c (sub h)) (.cut (.cut (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab .leaf .leaf) .leaf) (.cut .leaf .leaf)) (.slab .leaf .leaf)) (.cut (.slab .leaf .leaf) .leaf)) (.slab .leaf .leaf)) (.cut (.slab .leaf .leaf) .leaf)) (.slab (.cut .leaf .leaf) .leaf)) (.cut (.slab .leaf .leaf) .leaf)) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf)) .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def n105_4 := job226_105.block.steps[4]
private def n105_4bounds : List (ℕ × ℕ) := [(12,4)]
private def n105_4step : AbelStep := {n105_4 with height:=(41213/250000)}
theorem n105_4paid : PrimeHeightJob Block16.row job226_105 (bump n105_4) := by
  have identity : bump n105_4 = n105_4step := by
    have h : (bump n105_4).height = n105_4step.height := by decide +kernel
    simp only [bump,n105_4step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n105_4bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=n105_4bounds) (fun c h => Caps109u1.sound c (sub h)) (.cut (.cut (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab .leaf .leaf) .leaf) .leaf) (.slab .leaf .leaf)) (.cut (.slab .leaf .leaf) .leaf)) (.slab .leaf .leaf)) (.cut (.slab .leaf .leaf) .leaf)) (.slab .leaf .leaf)) (.cut (.slab .leaf .leaf) .leaf)) (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf .leaf)) .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def n105_5 := job226_105.block.steps[5]
private def n105_5bounds : List (ℕ × ℕ) := [(12,4)]
private def n105_5step : AbelStep := {n105_5 with height:=(153697/1000000)}
theorem n105_5paid : PrimeHeightJob Block16.row job226_105 (bump n105_5) := by
  have identity : bump n105_5 = n105_5step := by
    have h : (bump n105_5).height = n105_5step.height := by decide +kernel
    simp only [bump,n105_5step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n105_5bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=n105_5bounds) (fun c h => Caps109u1.sound c (sub h)) (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab .leaf .leaf) .leaf) .leaf) .leaf) (.cut .leaf .leaf)) (.slab .leaf .leaf)) (.cut (.slab .leaf .leaf) .leaf)) (.slab .leaf .leaf)) (.cut (.slab .leaf .leaf) .leaf)) (.slab .leaf .leaf)) (.cut (.slab (.cut .leaf .leaf) .leaf) .leaf)) (.slab .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def n106_0 := job226_106.block.steps[0]
private def n106_0bounds : List (ℕ × ℕ) := [(12,4)]
private def n106_0step : AbelStep := {n106_0 with height:=(9453/62500)}
theorem n106_0paid : PrimeHeightJob Block16.row job226_106 (bump n106_0) := by
  have identity : bump n106_0 = n106_0step := by
    have h : (bump n106_0).height = n106_0step.height := by decide +kernel
    simp only [bump,n106_0step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n106_0bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=n106_0bounds) (fun c h => Caps109u1.sound c (sub h)) (.cut (.cut (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab .leaf .leaf) .leaf) .leaf) .leaf) (.cut .leaf .leaf)) (.slab .leaf .leaf)) (.cut (.slab .leaf .leaf) .leaf)) (.slab .leaf .leaf)) (.cut (.slab .leaf .leaf) .leaf)) (.slab .leaf .leaf)) .leaf) .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def n106_1 := job226_106.block.steps[1]
private def n106_1bounds : List (ℕ × ℕ) := [(12,4)]
private def n106_1step : AbelStep := {n106_1 with height:=(35391/250000)}
theorem n106_1paid : PrimeHeightJob Block16.row job226_106 (bump n106_1) := by
  have identity : bump n106_1 = n106_1step := by
    have h : (bump n106_1).height = n106_1step.height := by decide +kernel
    simp only [bump,n106_1step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n106_1bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=n106_1bounds) (fun c h => Caps109u1.sound c (sub h)) (.cut (.cut (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab .leaf .leaf) .leaf) (.cut .leaf .leaf)) .leaf) (.cut (.slab .leaf .leaf) .leaf)) .leaf) (.cut (.slab .leaf .leaf) .leaf)) (.slab .leaf .leaf)) (.cut (.slab (.cut .leaf .leaf) .leaf) .leaf)) (.slab .leaf .leaf)) .leaf) .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def n106_2 := job226_106.block.steps[2]
private def n106_2bounds : List (ℕ × ℕ) := [(12,4)]
private def n106_2step : AbelStep := {n106_2 with height:=(128269/1000000)}
theorem n106_2paid : PrimeHeightJob Block16.row job226_106 (bump n106_2) := by
  have identity : bump n106_2 = n106_2step := by
    have h : (bump n106_2).height = n106_2step.height := by decide +kernel
    simp only [bump,n106_2step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n106_2bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=n106_2bounds) (fun c h => Caps109u1.sound c (sub h)) (.cut (.cut (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab .leaf .leaf) .leaf) (.cut .leaf .leaf)) .leaf) (.cut (.slab .leaf .leaf) .leaf)) .leaf) (.cut (.slab .leaf .leaf) .leaf)) .leaf) (.cut (.slab (.cut .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def n107_4 := job226_107.block.steps[4]
private def n107_4bounds : List (ℕ × ℕ) := [(7,3), (13,5)]
private def n107_4step : AbelStep := {n107_4 with height:=(7807/500000)}
theorem n107_4paid : PrimeHeightJob Block16.row job226_107 (bump n107_4) := by
  have identity : bump n107_4 = n107_4step := by
    have h : (bump n107_4).height = n107_4step.height := by decide +kernel
    simp only [bump,n107_4step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n107_4bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=n107_4bounds) (fun c h => Caps113u1.sound c (sub h)) (.cut (.cut (.cut (.cut (.cut (.cut (.slab (.cut (.slab (.cut (.slab .leaf .leaf) .leaf) .leaf) .leaf) (.cut (.slab .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def n108_0 := job226_108.block.steps[0]
private def n108_0bounds : List (ℕ × ℕ) := [(7,3), (13,5)]
private def n108_0step : AbelStep := {n108_0 with height:=(91/125000)}
theorem n108_0paid : PrimeHeightJob Block16.row job226_108 (bump n108_0) := by
  have identity : bump n108_0 = n108_0step := by
    have h : (bump n108_0).height = n108_0step.height := by decide +kernel
    simp only [bump,n108_0step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n108_0bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=n108_0bounds) (fun c h => Caps113u1.sound c (sub h)) (.cut (.cut (.cut (.cut (.cut (.cut (.slab .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms n108_0paid
end ClosedCusp.Reprice
