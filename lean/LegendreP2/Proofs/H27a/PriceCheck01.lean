import LegendreP2.Proofs.H27a.PriceData
import LegendreP2.Proofs.H27a.PriceInteger
/-! S8/S7. Check the piecewise quadratic inequalities on layers 1–6. -/
namespace LegendreP2.Proofs.H27a.Price
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

#time private theorem cell1_0 : integerBlock pieces 1 0 32 = true := by decide +kernel
#time private theorem cell1_1 : integerBlock pieces 1 32 32 = true := by decide +kernel
#time private theorem cell1_2 : integerBlock pieces 1 64 32 = true := by decide +kernel
#time private theorem cell1_3 : integerBlock pieces 1 96 32 = true := by decide +kernel
#time private theorem cell1_4 : integerBlock pieces 1 128 32 = true := by decide +kernel
#time private theorem cell1_5 : integerBlock pieces 1 160 32 = true := by decide +kernel
#time private theorem cell1_6 : integerBlock pieces 1 192 32 = true := by decide +kernel
#time private theorem cell1_7 : integerBlock pieces 1 224 32 = true := by decide +kernel
#time private theorem cell1_8 : integerBlock pieces 1 256 32 = true := by decide +kernel
#time private theorem cell1_9 : integerBlock pieces 1 288 32 = true := by decide +kernel
#time private theorem cell1_10 : integerBlock pieces 1 320 32 = true := by decide +kernel
#time private theorem cell1_11 : integerBlock pieces 1 352 32 = true := by decide +kernel

private theorem blocks1 : ∀ b : Fin 12, integerBlock pieces 1 (32*b.val) 32 = true
  | ⟨0,_⟩ => cell1_0
  | ⟨1,_⟩ => cell1_1
  | ⟨2,_⟩ => cell1_2
  | ⟨3,_⟩ => cell1_3
  | ⟨4,_⟩ => cell1_4
  | ⟨5,_⟩ => cell1_5
  | ⟨6,_⟩ => cell1_6
  | ⟨7,_⟩ => cell1_7
  | ⟨8,_⟩ => cell1_8
  | ⟨9,_⟩ => cell1_9
  | ⟨10,_⟩ => cell1_10
  | ⟨11,_⟩ => cell1_11
  | ⟨b+12,h⟩ => by omega

theorem valid1 (j : Fin (3*coarse)) : CellOK pieces 1 j := by
  have hj : j.val < 384 := j.isLt
  have hb := blocks1 ⟨j.val/32,by omega⟩
  have h := integerBlock_sound pieces 1 (32*(j.val/32)) 32 hb (j.val%32) (by omega)
  simpa only [Nat.div_add_mod] using h

#time private theorem cell2_0 : integerBlock pieces 2 0 32 = true := by decide +kernel
#time private theorem cell2_1 : integerBlock pieces 2 32 32 = true := by decide +kernel
#time private theorem cell2_2 : integerBlock pieces 2 64 32 = true := by decide +kernel
#time private theorem cell2_3 : integerBlock pieces 2 96 32 = true := by decide +kernel
#time private theorem cell2_4 : integerBlock pieces 2 128 32 = true := by decide +kernel
#time private theorem cell2_5 : integerBlock pieces 2 160 32 = true := by decide +kernel
#time private theorem cell2_6 : integerBlock pieces 2 192 32 = true := by decide +kernel
#time private theorem cell2_7 : integerBlock pieces 2 224 32 = true := by decide +kernel
#time private theorem cell2_8 : integerBlock pieces 2 256 32 = true := by decide +kernel
#time private theorem cell2_9 : integerBlock pieces 2 288 32 = true := by decide +kernel
#time private theorem cell2_10 : integerBlock pieces 2 320 32 = true := by decide +kernel
#time private theorem cell2_11 : integerBlock pieces 2 352 32 = true := by decide +kernel
#time private theorem cell2_12 : integerBlock pieces 2 384 32 = true := by decide +kernel
#time private theorem cell2_13 : integerBlock pieces 2 416 32 = true := by decide +kernel
#time private theorem cell2_14 : integerBlock pieces 2 448 32 = true := by decide +kernel
#time private theorem cell2_15 : integerBlock pieces 2 480 32 = true := by decide +kernel

private theorem blocks2 : ∀ b : Fin 16, integerBlock pieces 2 (32*b.val) 32 = true
  | ⟨0,_⟩ => cell2_0
  | ⟨1,_⟩ => cell2_1
  | ⟨2,_⟩ => cell2_2
  | ⟨3,_⟩ => cell2_3
  | ⟨4,_⟩ => cell2_4
  | ⟨5,_⟩ => cell2_5
  | ⟨6,_⟩ => cell2_6
  | ⟨7,_⟩ => cell2_7
  | ⟨8,_⟩ => cell2_8
  | ⟨9,_⟩ => cell2_9
  | ⟨10,_⟩ => cell2_10
  | ⟨11,_⟩ => cell2_11
  | ⟨12,_⟩ => cell2_12
  | ⟨13,_⟩ => cell2_13
  | ⟨14,_⟩ => cell2_14
  | ⟨15,_⟩ => cell2_15
  | ⟨b+16,h⟩ => by omega

theorem valid2 (j : Fin (4*coarse)) : CellOK pieces 2 j := by
  have hj : j.val < 512 := j.isLt
  have hb := blocks2 ⟨j.val/32,by omega⟩
  have h := integerBlock_sound pieces 2 (32*(j.val/32)) 32 hb (j.val%32) (by omega)
  simpa only [Nat.div_add_mod] using h

#time private theorem cell3_0 : integerBlock pieces 3 0 32 = true := by decide +kernel
#time private theorem cell3_1 : integerBlock pieces 3 32 32 = true := by decide +kernel
#time private theorem cell3_2 : integerBlock pieces 3 64 32 = true := by decide +kernel
#time private theorem cell3_3 : integerBlock pieces 3 96 32 = true := by decide +kernel
#time private theorem cell3_4 : integerBlock pieces 3 128 32 = true := by decide +kernel
#time private theorem cell3_5 : integerBlock pieces 3 160 32 = true := by decide +kernel
#time private theorem cell3_6 : integerBlock pieces 3 192 32 = true := by decide +kernel
#time private theorem cell3_7 : integerBlock pieces 3 224 32 = true := by decide +kernel
#time private theorem cell3_8 : integerBlock pieces 3 256 32 = true := by decide +kernel
#time private theorem cell3_9 : integerBlock pieces 3 288 32 = true := by decide +kernel
#time private theorem cell3_10 : integerBlock pieces 3 320 32 = true := by decide +kernel
#time private theorem cell3_11 : integerBlock pieces 3 352 32 = true := by decide +kernel
#time private theorem cell3_12 : integerBlock pieces 3 384 32 = true := by decide +kernel
#time private theorem cell3_13 : integerBlock pieces 3 416 32 = true := by decide +kernel
#time private theorem cell3_14 : integerBlock pieces 3 448 32 = true := by decide +kernel
#time private theorem cell3_15 : integerBlock pieces 3 480 32 = true := by decide +kernel
#time private theorem cell3_16 : integerBlock pieces 3 512 32 = true := by decide +kernel
#time private theorem cell3_17 : integerBlock pieces 3 544 32 = true := by decide +kernel
#time private theorem cell3_18 : integerBlock pieces 3 576 32 = true := by decide +kernel
#time private theorem cell3_19 : integerBlock pieces 3 608 32 = true := by decide +kernel

private theorem blocks3 : ∀ b : Fin 20, integerBlock pieces 3 (32*b.val) 32 = true
  | ⟨0,_⟩ => cell3_0
  | ⟨1,_⟩ => cell3_1
  | ⟨2,_⟩ => cell3_2
  | ⟨3,_⟩ => cell3_3
  | ⟨4,_⟩ => cell3_4
  | ⟨5,_⟩ => cell3_5
  | ⟨6,_⟩ => cell3_6
  | ⟨7,_⟩ => cell3_7
  | ⟨8,_⟩ => cell3_8
  | ⟨9,_⟩ => cell3_9
  | ⟨10,_⟩ => cell3_10
  | ⟨11,_⟩ => cell3_11
  | ⟨12,_⟩ => cell3_12
  | ⟨13,_⟩ => cell3_13
  | ⟨14,_⟩ => cell3_14
  | ⟨15,_⟩ => cell3_15
  | ⟨16,_⟩ => cell3_16
  | ⟨17,_⟩ => cell3_17
  | ⟨18,_⟩ => cell3_18
  | ⟨19,_⟩ => cell3_19
  | ⟨b+20,h⟩ => by omega

theorem valid3 (j : Fin (5*coarse)) : CellOK pieces 3 j := by
  have hj : j.val < 640 := j.isLt
  have hb := blocks3 ⟨j.val/32,by omega⟩
  have h := integerBlock_sound pieces 3 (32*(j.val/32)) 32 hb (j.val%32) (by omega)
  simpa only [Nat.div_add_mod] using h

#time private theorem cell4_0 : integerBlock pieces 4 0 32 = true := by decide +kernel
#time private theorem cell4_1 : integerBlock pieces 4 32 32 = true := by decide +kernel
#time private theorem cell4_2 : integerBlock pieces 4 64 32 = true := by decide +kernel
#time private theorem cell4_3 : integerBlock pieces 4 96 32 = true := by decide +kernel
#time private theorem cell4_4 : integerBlock pieces 4 128 32 = true := by decide +kernel
#time private theorem cell4_5 : integerBlock pieces 4 160 32 = true := by decide +kernel
#time private theorem cell4_6 : integerBlock pieces 4 192 32 = true := by decide +kernel
#time private theorem cell4_7 : integerBlock pieces 4 224 32 = true := by decide +kernel
#time private theorem cell4_8 : integerBlock pieces 4 256 32 = true := by decide +kernel
#time private theorem cell4_9 : integerBlock pieces 4 288 32 = true := by decide +kernel
#time private theorem cell4_10 : integerBlock pieces 4 320 32 = true := by decide +kernel
#time private theorem cell4_11 : integerBlock pieces 4 352 32 = true := by decide +kernel
#time private theorem cell4_12 : integerBlock pieces 4 384 32 = true := by decide +kernel
#time private theorem cell4_13 : integerBlock pieces 4 416 32 = true := by decide +kernel
#time private theorem cell4_14 : integerBlock pieces 4 448 32 = true := by decide +kernel
#time private theorem cell4_15 : integerBlock pieces 4 480 32 = true := by decide +kernel
#time private theorem cell4_16 : integerBlock pieces 4 512 32 = true := by decide +kernel
#time private theorem cell4_17 : integerBlock pieces 4 544 32 = true := by decide +kernel
#time private theorem cell4_18 : integerBlock pieces 4 576 32 = true := by decide +kernel
#time private theorem cell4_19 : integerBlock pieces 4 608 32 = true := by decide +kernel
#time private theorem cell4_20 : integerBlock pieces 4 640 32 = true := by decide +kernel
#time private theorem cell4_21 : integerBlock pieces 4 672 32 = true := by decide +kernel
#time private theorem cell4_22 : integerBlock pieces 4 704 32 = true := by decide +kernel
#time private theorem cell4_23 : integerBlock pieces 4 736 32 = true := by decide +kernel

private theorem blocks4 : ∀ b : Fin 24, integerBlock pieces 4 (32*b.val) 32 = true
  | ⟨0,_⟩ => cell4_0
  | ⟨1,_⟩ => cell4_1
  | ⟨2,_⟩ => cell4_2
  | ⟨3,_⟩ => cell4_3
  | ⟨4,_⟩ => cell4_4
  | ⟨5,_⟩ => cell4_5
  | ⟨6,_⟩ => cell4_6
  | ⟨7,_⟩ => cell4_7
  | ⟨8,_⟩ => cell4_8
  | ⟨9,_⟩ => cell4_9
  | ⟨10,_⟩ => cell4_10
  | ⟨11,_⟩ => cell4_11
  | ⟨12,_⟩ => cell4_12
  | ⟨13,_⟩ => cell4_13
  | ⟨14,_⟩ => cell4_14
  | ⟨15,_⟩ => cell4_15
  | ⟨16,_⟩ => cell4_16
  | ⟨17,_⟩ => cell4_17
  | ⟨18,_⟩ => cell4_18
  | ⟨19,_⟩ => cell4_19
  | ⟨20,_⟩ => cell4_20
  | ⟨21,_⟩ => cell4_21
  | ⟨22,_⟩ => cell4_22
  | ⟨23,_⟩ => cell4_23
  | ⟨b+24,h⟩ => by omega

theorem valid4 (j : Fin (6*coarse)) : CellOK pieces 4 j := by
  have hj : j.val < 768 := j.isLt
  have hb := blocks4 ⟨j.val/32,by omega⟩
  have h := integerBlock_sound pieces 4 (32*(j.val/32)) 32 hb (j.val%32) (by omega)
  simpa only [Nat.div_add_mod] using h

#time private theorem cell5_0 : integerBlock pieces 5 0 32 = true := by decide +kernel
#time private theorem cell5_1 : integerBlock pieces 5 32 32 = true := by decide +kernel
#time private theorem cell5_2 : integerBlock pieces 5 64 32 = true := by decide +kernel
#time private theorem cell5_3 : integerBlock pieces 5 96 32 = true := by decide +kernel
#time private theorem cell5_4 : integerBlock pieces 5 128 32 = true := by decide +kernel
#time private theorem cell5_5 : integerBlock pieces 5 160 32 = true := by decide +kernel
#time private theorem cell5_6 : integerBlock pieces 5 192 32 = true := by decide +kernel
#time private theorem cell5_7 : integerBlock pieces 5 224 32 = true := by decide +kernel
#time private theorem cell5_8 : integerBlock pieces 5 256 32 = true := by decide +kernel
#time private theorem cell5_9 : integerBlock pieces 5 288 32 = true := by decide +kernel
#time private theorem cell5_10 : integerBlock pieces 5 320 32 = true := by decide +kernel
#time private theorem cell5_11 : integerBlock pieces 5 352 32 = true := by decide +kernel
#time private theorem cell5_12 : integerBlock pieces 5 384 32 = true := by decide +kernel
#time private theorem cell5_13 : integerBlock pieces 5 416 32 = true := by decide +kernel
#time private theorem cell5_14 : integerBlock pieces 5 448 32 = true := by decide +kernel
#time private theorem cell5_15 : integerBlock pieces 5 480 32 = true := by decide +kernel
#time private theorem cell5_16 : integerBlock pieces 5 512 32 = true := by decide +kernel
#time private theorem cell5_17 : integerBlock pieces 5 544 32 = true := by decide +kernel
#time private theorem cell5_18 : integerBlock pieces 5 576 32 = true := by decide +kernel
#time private theorem cell5_19 : integerBlock pieces 5 608 32 = true := by decide +kernel
#time private theorem cell5_20 : integerBlock pieces 5 640 32 = true := by decide +kernel
#time private theorem cell5_21 : integerBlock pieces 5 672 32 = true := by decide +kernel
#time private theorem cell5_22 : integerBlock pieces 5 704 32 = true := by decide +kernel
#time private theorem cell5_23 : integerBlock pieces 5 736 32 = true := by decide +kernel
#time private theorem cell5_24 : integerBlock pieces 5 768 32 = true := by decide +kernel
#time private theorem cell5_25 : integerBlock pieces 5 800 32 = true := by decide +kernel
#time private theorem cell5_26 : integerBlock pieces 5 832 32 = true := by decide +kernel
#time private theorem cell5_27 : integerBlock pieces 5 864 32 = true := by decide +kernel

private theorem blocks5 : ∀ b : Fin 28, integerBlock pieces 5 (32*b.val) 32 = true
  | ⟨0,_⟩ => cell5_0
  | ⟨1,_⟩ => cell5_1
  | ⟨2,_⟩ => cell5_2
  | ⟨3,_⟩ => cell5_3
  | ⟨4,_⟩ => cell5_4
  | ⟨5,_⟩ => cell5_5
  | ⟨6,_⟩ => cell5_6
  | ⟨7,_⟩ => cell5_7
  | ⟨8,_⟩ => cell5_8
  | ⟨9,_⟩ => cell5_9
  | ⟨10,_⟩ => cell5_10
  | ⟨11,_⟩ => cell5_11
  | ⟨12,_⟩ => cell5_12
  | ⟨13,_⟩ => cell5_13
  | ⟨14,_⟩ => cell5_14
  | ⟨15,_⟩ => cell5_15
  | ⟨16,_⟩ => cell5_16
  | ⟨17,_⟩ => cell5_17
  | ⟨18,_⟩ => cell5_18
  | ⟨19,_⟩ => cell5_19
  | ⟨20,_⟩ => cell5_20
  | ⟨21,_⟩ => cell5_21
  | ⟨22,_⟩ => cell5_22
  | ⟨23,_⟩ => cell5_23
  | ⟨24,_⟩ => cell5_24
  | ⟨25,_⟩ => cell5_25
  | ⟨26,_⟩ => cell5_26
  | ⟨27,_⟩ => cell5_27
  | ⟨b+28,h⟩ => by omega

theorem valid5 (j : Fin (7*coarse)) : CellOK pieces 5 j := by
  have hj : j.val < 896 := j.isLt
  have hb := blocks5 ⟨j.val/32,by omega⟩
  have h := integerBlock_sound pieces 5 (32*(j.val/32)) 32 hb (j.val%32) (by omega)
  simpa only [Nat.div_add_mod] using h

#time private theorem cell6_0 : integerBlock pieces 6 0 32 = true := by decide +kernel
#time private theorem cell6_1 : integerBlock pieces 6 32 32 = true := by decide +kernel
#time private theorem cell6_2 : integerBlock pieces 6 64 32 = true := by decide +kernel
#time private theorem cell6_3 : integerBlock pieces 6 96 32 = true := by decide +kernel
#time private theorem cell6_4 : integerBlock pieces 6 128 32 = true := by decide +kernel
#time private theorem cell6_5 : integerBlock pieces 6 160 32 = true := by decide +kernel
#time private theorem cell6_6 : integerBlock pieces 6 192 32 = true := by decide +kernel
#time private theorem cell6_7 : integerBlock pieces 6 224 32 = true := by decide +kernel
#time private theorem cell6_8 : integerBlock pieces 6 256 32 = true := by decide +kernel
#time private theorem cell6_9 : integerBlock pieces 6 288 32 = true := by decide +kernel
#time private theorem cell6_10 : integerBlock pieces 6 320 32 = true := by decide +kernel
#time private theorem cell6_11 : integerBlock pieces 6 352 32 = true := by decide +kernel
#time private theorem cell6_12 : integerBlock pieces 6 384 32 = true := by decide +kernel
#time private theorem cell6_13 : integerBlock pieces 6 416 32 = true := by decide +kernel
#time private theorem cell6_14 : integerBlock pieces 6 448 32 = true := by decide +kernel
#time private theorem cell6_15 : integerBlock pieces 6 480 32 = true := by decide +kernel
#time private theorem cell6_16 : integerBlock pieces 6 512 32 = true := by decide +kernel
#time private theorem cell6_17 : integerBlock pieces 6 544 32 = true := by decide +kernel
#time private theorem cell6_18 : integerBlock pieces 6 576 32 = true := by decide +kernel
#time private theorem cell6_19 : integerBlock pieces 6 608 32 = true := by decide +kernel
#time private theorem cell6_20 : integerBlock pieces 6 640 32 = true := by decide +kernel
#time private theorem cell6_21 : integerBlock pieces 6 672 32 = true := by decide +kernel
#time private theorem cell6_22 : integerBlock pieces 6 704 32 = true := by decide +kernel
#time private theorem cell6_23 : integerBlock pieces 6 736 32 = true := by decide +kernel
#time private theorem cell6_24 : integerBlock pieces 6 768 32 = true := by decide +kernel
#time private theorem cell6_25 : integerBlock pieces 6 800 32 = true := by decide +kernel
#time private theorem cell6_26 : integerBlock pieces 6 832 32 = true := by decide +kernel
#time private theorem cell6_27 : integerBlock pieces 6 864 32 = true := by decide +kernel
#time private theorem cell6_28 : integerBlock pieces 6 896 32 = true := by decide +kernel
#time private theorem cell6_29 : integerBlock pieces 6 928 32 = true := by decide +kernel
#time private theorem cell6_30 : integerBlock pieces 6 960 32 = true := by decide +kernel
#time private theorem cell6_31 : integerBlock pieces 6 992 32 = true := by decide +kernel

private theorem blocks6 : ∀ b : Fin 32, integerBlock pieces 6 (32*b.val) 32 = true
  | ⟨0,_⟩ => cell6_0
  | ⟨1,_⟩ => cell6_1
  | ⟨2,_⟩ => cell6_2
  | ⟨3,_⟩ => cell6_3
  | ⟨4,_⟩ => cell6_4
  | ⟨5,_⟩ => cell6_5
  | ⟨6,_⟩ => cell6_6
  | ⟨7,_⟩ => cell6_7
  | ⟨8,_⟩ => cell6_8
  | ⟨9,_⟩ => cell6_9
  | ⟨10,_⟩ => cell6_10
  | ⟨11,_⟩ => cell6_11
  | ⟨12,_⟩ => cell6_12
  | ⟨13,_⟩ => cell6_13
  | ⟨14,_⟩ => cell6_14
  | ⟨15,_⟩ => cell6_15
  | ⟨16,_⟩ => cell6_16
  | ⟨17,_⟩ => cell6_17
  | ⟨18,_⟩ => cell6_18
  | ⟨19,_⟩ => cell6_19
  | ⟨20,_⟩ => cell6_20
  | ⟨21,_⟩ => cell6_21
  | ⟨22,_⟩ => cell6_22
  | ⟨23,_⟩ => cell6_23
  | ⟨24,_⟩ => cell6_24
  | ⟨25,_⟩ => cell6_25
  | ⟨26,_⟩ => cell6_26
  | ⟨27,_⟩ => cell6_27
  | ⟨28,_⟩ => cell6_28
  | ⟨29,_⟩ => cell6_29
  | ⟨30,_⟩ => cell6_30
  | ⟨31,_⟩ => cell6_31
  | ⟨b+32,h⟩ => by omega

theorem valid6 (j : Fin (8*coarse)) : CellOK pieces 6 j := by
  have hj : j.val < 1024 := j.isLt
  have hb := blocks6 ⟨j.val/32,by omega⟩
  have h := integerBlock_sound pieces 6 (32*(j.val/32)) 32 hb (j.val%32) (by omega)
  simpa only [Nat.div_add_mod] using h

end LegendreP2.Proofs.H27a.Price
