import LegendreP2.Proofs.H27a.PriceData
import LegendreP2.Proofs.H27a.PriceInteger
/-! S8/S7. Check the piecewise quadratic inequalities on layers 7–10. -/
namespace LegendreP2.Proofs.H27a.Price
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

#time private theorem cell7_0 : integerBlock pieces 7 0 32 = true := by decide +kernel
#time private theorem cell7_1 : integerBlock pieces 7 32 32 = true := by decide +kernel
#time private theorem cell7_2 : integerBlock pieces 7 64 32 = true := by decide +kernel
#time private theorem cell7_3 : integerBlock pieces 7 96 32 = true := by decide +kernel
#time private theorem cell7_4 : integerBlock pieces 7 128 32 = true := by decide +kernel
#time private theorem cell7_5 : integerBlock pieces 7 160 32 = true := by decide +kernel
#time private theorem cell7_6 : integerBlock pieces 7 192 32 = true := by decide +kernel
#time private theorem cell7_7 : integerBlock pieces 7 224 32 = true := by decide +kernel
#time private theorem cell7_8 : integerBlock pieces 7 256 32 = true := by decide +kernel
#time private theorem cell7_9 : integerBlock pieces 7 288 32 = true := by decide +kernel
#time private theorem cell7_10 : integerBlock pieces 7 320 32 = true := by decide +kernel
#time private theorem cell7_11 : integerBlock pieces 7 352 32 = true := by decide +kernel
#time private theorem cell7_12 : integerBlock pieces 7 384 32 = true := by decide +kernel
#time private theorem cell7_13 : integerBlock pieces 7 416 32 = true := by decide +kernel
#time private theorem cell7_14 : integerBlock pieces 7 448 32 = true := by decide +kernel
#time private theorem cell7_15 : integerBlock pieces 7 480 32 = true := by decide +kernel
#time private theorem cell7_16 : integerBlock pieces 7 512 32 = true := by decide +kernel
#time private theorem cell7_17 : integerBlock pieces 7 544 32 = true := by decide +kernel
#time private theorem cell7_18 : integerBlock pieces 7 576 32 = true := by decide +kernel
#time private theorem cell7_19 : integerBlock pieces 7 608 32 = true := by decide +kernel
#time private theorem cell7_20 : integerBlock pieces 7 640 32 = true := by decide +kernel
#time private theorem cell7_21 : integerBlock pieces 7 672 32 = true := by decide +kernel
#time private theorem cell7_22 : integerBlock pieces 7 704 32 = true := by decide +kernel
#time private theorem cell7_23 : integerBlock pieces 7 736 32 = true := by decide +kernel
#time private theorem cell7_24 : integerBlock pieces 7 768 32 = true := by decide +kernel
#time private theorem cell7_25 : integerBlock pieces 7 800 32 = true := by decide +kernel
#time private theorem cell7_26 : integerBlock pieces 7 832 32 = true := by decide +kernel
#time private theorem cell7_27 : integerBlock pieces 7 864 32 = true := by decide +kernel
#time private theorem cell7_28 : integerBlock pieces 7 896 32 = true := by decide +kernel
#time private theorem cell7_29 : integerBlock pieces 7 928 32 = true := by decide +kernel
#time private theorem cell7_30 : integerBlock pieces 7 960 32 = true := by decide +kernel
#time private theorem cell7_31 : integerBlock pieces 7 992 32 = true := by decide +kernel
#time private theorem cell7_32 : integerBlock pieces 7 1024 32 = true := by decide +kernel
#time private theorem cell7_33 : integerBlock pieces 7 1056 32 = true := by decide +kernel
#time private theorem cell7_34 : integerBlock pieces 7 1088 32 = true := by decide +kernel
#time private theorem cell7_35 : integerBlock pieces 7 1120 32 = true := by decide +kernel

private theorem blocks7 : ∀ b : Fin 36, integerBlock pieces 7 (32*b.val) 32 = true
  | ⟨0,_⟩ => cell7_0
  | ⟨1,_⟩ => cell7_1
  | ⟨2,_⟩ => cell7_2
  | ⟨3,_⟩ => cell7_3
  | ⟨4,_⟩ => cell7_4
  | ⟨5,_⟩ => cell7_5
  | ⟨6,_⟩ => cell7_6
  | ⟨7,_⟩ => cell7_7
  | ⟨8,_⟩ => cell7_8
  | ⟨9,_⟩ => cell7_9
  | ⟨10,_⟩ => cell7_10
  | ⟨11,_⟩ => cell7_11
  | ⟨12,_⟩ => cell7_12
  | ⟨13,_⟩ => cell7_13
  | ⟨14,_⟩ => cell7_14
  | ⟨15,_⟩ => cell7_15
  | ⟨16,_⟩ => cell7_16
  | ⟨17,_⟩ => cell7_17
  | ⟨18,_⟩ => cell7_18
  | ⟨19,_⟩ => cell7_19
  | ⟨20,_⟩ => cell7_20
  | ⟨21,_⟩ => cell7_21
  | ⟨22,_⟩ => cell7_22
  | ⟨23,_⟩ => cell7_23
  | ⟨24,_⟩ => cell7_24
  | ⟨25,_⟩ => cell7_25
  | ⟨26,_⟩ => cell7_26
  | ⟨27,_⟩ => cell7_27
  | ⟨28,_⟩ => cell7_28
  | ⟨29,_⟩ => cell7_29
  | ⟨30,_⟩ => cell7_30
  | ⟨31,_⟩ => cell7_31
  | ⟨32,_⟩ => cell7_32
  | ⟨33,_⟩ => cell7_33
  | ⟨34,_⟩ => cell7_34
  | ⟨35,_⟩ => cell7_35
  | ⟨b+36,h⟩ => by omega

theorem valid7 (j : Fin (9*coarse)) : CellOK pieces 7 j := by
  have hj : j.val < 1152 := j.isLt
  have hb := blocks7 ⟨j.val/32,by omega⟩
  have h := integerBlock_sound pieces 7 (32*(j.val/32)) 32 hb (j.val%32) (by omega)
  simpa only [Nat.div_add_mod] using h

#time private theorem cell8_0 : integerBlock pieces 8 0 32 = true := by decide +kernel
#time private theorem cell8_1 : integerBlock pieces 8 32 32 = true := by decide +kernel
#time private theorem cell8_2 : integerBlock pieces 8 64 32 = true := by decide +kernel
#time private theorem cell8_3 : integerBlock pieces 8 96 32 = true := by decide +kernel
#time private theorem cell8_4 : integerBlock pieces 8 128 32 = true := by decide +kernel
#time private theorem cell8_5 : integerBlock pieces 8 160 32 = true := by decide +kernel
#time private theorem cell8_6 : integerBlock pieces 8 192 32 = true := by decide +kernel
#time private theorem cell8_7 : integerBlock pieces 8 224 32 = true := by decide +kernel
#time private theorem cell8_8 : integerBlock pieces 8 256 32 = true := by decide +kernel
#time private theorem cell8_9 : integerBlock pieces 8 288 32 = true := by decide +kernel
#time private theorem cell8_10 : integerBlock pieces 8 320 32 = true := by decide +kernel
#time private theorem cell8_11 : integerBlock pieces 8 352 32 = true := by decide +kernel
#time private theorem cell8_12 : integerBlock pieces 8 384 32 = true := by decide +kernel
#time private theorem cell8_13 : integerBlock pieces 8 416 32 = true := by decide +kernel
#time private theorem cell8_14 : integerBlock pieces 8 448 32 = true := by decide +kernel
#time private theorem cell8_15 : integerBlock pieces 8 480 32 = true := by decide +kernel
#time private theorem cell8_16 : integerBlock pieces 8 512 32 = true := by decide +kernel
#time private theorem cell8_17 : integerBlock pieces 8 544 32 = true := by decide +kernel
#time private theorem cell8_18 : integerBlock pieces 8 576 32 = true := by decide +kernel
#time private theorem cell8_19 : integerBlock pieces 8 608 32 = true := by decide +kernel
#time private theorem cell8_20 : integerBlock pieces 8 640 32 = true := by decide +kernel
#time private theorem cell8_21 : integerBlock pieces 8 672 32 = true := by decide +kernel
#time private theorem cell8_22 : integerBlock pieces 8 704 32 = true := by decide +kernel
#time private theorem cell8_23 : integerBlock pieces 8 736 32 = true := by decide +kernel
#time private theorem cell8_24 : integerBlock pieces 8 768 32 = true := by decide +kernel
#time private theorem cell8_25 : integerBlock pieces 8 800 32 = true := by decide +kernel
#time private theorem cell8_26 : integerBlock pieces 8 832 32 = true := by decide +kernel
#time private theorem cell8_27 : integerBlock pieces 8 864 32 = true := by decide +kernel
#time private theorem cell8_28 : integerBlock pieces 8 896 32 = true := by decide +kernel
#time private theorem cell8_29 : integerBlock pieces 8 928 32 = true := by decide +kernel
#time private theorem cell8_30 : integerBlock pieces 8 960 32 = true := by decide +kernel
#time private theorem cell8_31 : integerBlock pieces 8 992 32 = true := by decide +kernel
#time private theorem cell8_32 : integerBlock pieces 8 1024 32 = true := by decide +kernel
#time private theorem cell8_33 : integerBlock pieces 8 1056 32 = true := by decide +kernel
#time private theorem cell8_34 : integerBlock pieces 8 1088 32 = true := by decide +kernel
#time private theorem cell8_35 : integerBlock pieces 8 1120 32 = true := by decide +kernel
#time private theorem cell8_36 : integerBlock pieces 8 1152 32 = true := by decide +kernel
#time private theorem cell8_37 : integerBlock pieces 8 1184 32 = true := by decide +kernel
#time private theorem cell8_38 : integerBlock pieces 8 1216 32 = true := by decide +kernel
#time private theorem cell8_39 : integerBlock pieces 8 1248 32 = true := by decide +kernel

private theorem blocks8 : ∀ b : Fin 40, integerBlock pieces 8 (32*b.val) 32 = true
  | ⟨0,_⟩ => cell8_0
  | ⟨1,_⟩ => cell8_1
  | ⟨2,_⟩ => cell8_2
  | ⟨3,_⟩ => cell8_3
  | ⟨4,_⟩ => cell8_4
  | ⟨5,_⟩ => cell8_5
  | ⟨6,_⟩ => cell8_6
  | ⟨7,_⟩ => cell8_7
  | ⟨8,_⟩ => cell8_8
  | ⟨9,_⟩ => cell8_9
  | ⟨10,_⟩ => cell8_10
  | ⟨11,_⟩ => cell8_11
  | ⟨12,_⟩ => cell8_12
  | ⟨13,_⟩ => cell8_13
  | ⟨14,_⟩ => cell8_14
  | ⟨15,_⟩ => cell8_15
  | ⟨16,_⟩ => cell8_16
  | ⟨17,_⟩ => cell8_17
  | ⟨18,_⟩ => cell8_18
  | ⟨19,_⟩ => cell8_19
  | ⟨20,_⟩ => cell8_20
  | ⟨21,_⟩ => cell8_21
  | ⟨22,_⟩ => cell8_22
  | ⟨23,_⟩ => cell8_23
  | ⟨24,_⟩ => cell8_24
  | ⟨25,_⟩ => cell8_25
  | ⟨26,_⟩ => cell8_26
  | ⟨27,_⟩ => cell8_27
  | ⟨28,_⟩ => cell8_28
  | ⟨29,_⟩ => cell8_29
  | ⟨30,_⟩ => cell8_30
  | ⟨31,_⟩ => cell8_31
  | ⟨32,_⟩ => cell8_32
  | ⟨33,_⟩ => cell8_33
  | ⟨34,_⟩ => cell8_34
  | ⟨35,_⟩ => cell8_35
  | ⟨36,_⟩ => cell8_36
  | ⟨37,_⟩ => cell8_37
  | ⟨38,_⟩ => cell8_38
  | ⟨39,_⟩ => cell8_39
  | ⟨b+40,h⟩ => by omega

theorem valid8 (j : Fin (10*coarse)) : CellOK pieces 8 j := by
  have hj : j.val < 1280 := j.isLt
  have hb := blocks8 ⟨j.val/32,by omega⟩
  have h := integerBlock_sound pieces 8 (32*(j.val/32)) 32 hb (j.val%32) (by omega)
  simpa only [Nat.div_add_mod] using h

#time private theorem cell9_0 : integerBlock pieces 9 0 32 = true := by decide +kernel
#time private theorem cell9_1 : integerBlock pieces 9 32 32 = true := by decide +kernel
#time private theorem cell9_2 : integerBlock pieces 9 64 32 = true := by decide +kernel
#time private theorem cell9_3 : integerBlock pieces 9 96 32 = true := by decide +kernel
#time private theorem cell9_4 : integerBlock pieces 9 128 32 = true := by decide +kernel
#time private theorem cell9_5 : integerBlock pieces 9 160 32 = true := by decide +kernel
#time private theorem cell9_6 : integerBlock pieces 9 192 32 = true := by decide +kernel
#time private theorem cell9_7 : integerBlock pieces 9 224 32 = true := by decide +kernel
#time private theorem cell9_8 : integerBlock pieces 9 256 32 = true := by decide +kernel
#time private theorem cell9_9 : integerBlock pieces 9 288 32 = true := by decide +kernel
#time private theorem cell9_10 : integerBlock pieces 9 320 32 = true := by decide +kernel
#time private theorem cell9_11 : integerBlock pieces 9 352 32 = true := by decide +kernel
#time private theorem cell9_12 : integerBlock pieces 9 384 32 = true := by decide +kernel
#time private theorem cell9_13 : integerBlock pieces 9 416 32 = true := by decide +kernel
#time private theorem cell9_14 : integerBlock pieces 9 448 32 = true := by decide +kernel
#time private theorem cell9_15 : integerBlock pieces 9 480 32 = true := by decide +kernel
#time private theorem cell9_16 : integerBlock pieces 9 512 32 = true := by decide +kernel
#time private theorem cell9_17 : integerBlock pieces 9 544 32 = true := by decide +kernel
#time private theorem cell9_18 : integerBlock pieces 9 576 32 = true := by decide +kernel
#time private theorem cell9_19 : integerBlock pieces 9 608 32 = true := by decide +kernel
#time private theorem cell9_20 : integerBlock pieces 9 640 32 = true := by decide +kernel
#time private theorem cell9_21 : integerBlock pieces 9 672 32 = true := by decide +kernel
#time private theorem cell9_22 : integerBlock pieces 9 704 32 = true := by decide +kernel
#time private theorem cell9_23 : integerBlock pieces 9 736 32 = true := by decide +kernel
#time private theorem cell9_24 : integerBlock pieces 9 768 32 = true := by decide +kernel
#time private theorem cell9_25 : integerBlock pieces 9 800 32 = true := by decide +kernel
#time private theorem cell9_26 : integerBlock pieces 9 832 32 = true := by decide +kernel
#time private theorem cell9_27 : integerBlock pieces 9 864 32 = true := by decide +kernel
#time private theorem cell9_28 : integerBlock pieces 9 896 32 = true := by decide +kernel
#time private theorem cell9_29 : integerBlock pieces 9 928 32 = true := by decide +kernel
#time private theorem cell9_30 : integerBlock pieces 9 960 32 = true := by decide +kernel
#time private theorem cell9_31 : integerBlock pieces 9 992 32 = true := by decide +kernel
#time private theorem cell9_32 : integerBlock pieces 9 1024 32 = true := by decide +kernel
#time private theorem cell9_33 : integerBlock pieces 9 1056 32 = true := by decide +kernel
#time private theorem cell9_34 : integerBlock pieces 9 1088 32 = true := by decide +kernel
#time private theorem cell9_35 : integerBlock pieces 9 1120 32 = true := by decide +kernel
#time private theorem cell9_36 : integerBlock pieces 9 1152 32 = true := by decide +kernel
#time private theorem cell9_37 : integerBlock pieces 9 1184 32 = true := by decide +kernel
#time private theorem cell9_38 : integerBlock pieces 9 1216 32 = true := by decide +kernel
#time private theorem cell9_39 : integerBlock pieces 9 1248 32 = true := by decide +kernel
#time private theorem cell9_40 : integerBlock pieces 9 1280 32 = true := by decide +kernel
#time private theorem cell9_41 : integerBlock pieces 9 1312 32 = true := by decide +kernel
#time private theorem cell9_42 : integerBlock pieces 9 1344 32 = true := by decide +kernel
#time private theorem cell9_43 : integerBlock pieces 9 1376 32 = true := by decide +kernel

private theorem blocks9 : ∀ b : Fin 44, integerBlock pieces 9 (32*b.val) 32 = true
  | ⟨0,_⟩ => cell9_0
  | ⟨1,_⟩ => cell9_1
  | ⟨2,_⟩ => cell9_2
  | ⟨3,_⟩ => cell9_3
  | ⟨4,_⟩ => cell9_4
  | ⟨5,_⟩ => cell9_5
  | ⟨6,_⟩ => cell9_6
  | ⟨7,_⟩ => cell9_7
  | ⟨8,_⟩ => cell9_8
  | ⟨9,_⟩ => cell9_9
  | ⟨10,_⟩ => cell9_10
  | ⟨11,_⟩ => cell9_11
  | ⟨12,_⟩ => cell9_12
  | ⟨13,_⟩ => cell9_13
  | ⟨14,_⟩ => cell9_14
  | ⟨15,_⟩ => cell9_15
  | ⟨16,_⟩ => cell9_16
  | ⟨17,_⟩ => cell9_17
  | ⟨18,_⟩ => cell9_18
  | ⟨19,_⟩ => cell9_19
  | ⟨20,_⟩ => cell9_20
  | ⟨21,_⟩ => cell9_21
  | ⟨22,_⟩ => cell9_22
  | ⟨23,_⟩ => cell9_23
  | ⟨24,_⟩ => cell9_24
  | ⟨25,_⟩ => cell9_25
  | ⟨26,_⟩ => cell9_26
  | ⟨27,_⟩ => cell9_27
  | ⟨28,_⟩ => cell9_28
  | ⟨29,_⟩ => cell9_29
  | ⟨30,_⟩ => cell9_30
  | ⟨31,_⟩ => cell9_31
  | ⟨32,_⟩ => cell9_32
  | ⟨33,_⟩ => cell9_33
  | ⟨34,_⟩ => cell9_34
  | ⟨35,_⟩ => cell9_35
  | ⟨36,_⟩ => cell9_36
  | ⟨37,_⟩ => cell9_37
  | ⟨38,_⟩ => cell9_38
  | ⟨39,_⟩ => cell9_39
  | ⟨40,_⟩ => cell9_40
  | ⟨41,_⟩ => cell9_41
  | ⟨42,_⟩ => cell9_42
  | ⟨43,_⟩ => cell9_43
  | ⟨b+44,h⟩ => by omega

theorem valid9 (j : Fin (11*coarse)) : CellOK pieces 9 j := by
  have hj : j.val < 1408 := j.isLt
  have hb := blocks9 ⟨j.val/32,by omega⟩
  have h := integerBlock_sound pieces 9 (32*(j.val/32)) 32 hb (j.val%32) (by omega)
  simpa only [Nat.div_add_mod] using h

#time private theorem cell10_0 : integerBlock pieces 10 0 32 = true := by decide +kernel
#time private theorem cell10_1 : integerBlock pieces 10 32 32 = true := by decide +kernel
#time private theorem cell10_2 : integerBlock pieces 10 64 32 = true := by decide +kernel
#time private theorem cell10_3 : integerBlock pieces 10 96 32 = true := by decide +kernel
#time private theorem cell10_4 : integerBlock pieces 10 128 32 = true := by decide +kernel
#time private theorem cell10_5 : integerBlock pieces 10 160 32 = true := by decide +kernel
#time private theorem cell10_6 : integerBlock pieces 10 192 32 = true := by decide +kernel
#time private theorem cell10_7 : integerBlock pieces 10 224 32 = true := by decide +kernel
#time private theorem cell10_8 : integerBlock pieces 10 256 32 = true := by decide +kernel
#time private theorem cell10_9 : integerBlock pieces 10 288 32 = true := by decide +kernel
#time private theorem cell10_10 : integerBlock pieces 10 320 32 = true := by decide +kernel
#time private theorem cell10_11 : integerBlock pieces 10 352 32 = true := by decide +kernel
#time private theorem cell10_12 : integerBlock pieces 10 384 32 = true := by decide +kernel
#time private theorem cell10_13 : integerBlock pieces 10 416 32 = true := by decide +kernel
#time private theorem cell10_14 : integerBlock pieces 10 448 32 = true := by decide +kernel
#time private theorem cell10_15 : integerBlock pieces 10 480 32 = true := by decide +kernel
#time private theorem cell10_16 : integerBlock pieces 10 512 32 = true := by decide +kernel
#time private theorem cell10_17 : integerBlock pieces 10 544 32 = true := by decide +kernel
#time private theorem cell10_18 : integerBlock pieces 10 576 32 = true := by decide +kernel
#time private theorem cell10_19 : integerBlock pieces 10 608 32 = true := by decide +kernel
#time private theorem cell10_20 : integerBlock pieces 10 640 32 = true := by decide +kernel
#time private theorem cell10_21 : integerBlock pieces 10 672 32 = true := by decide +kernel
#time private theorem cell10_22 : integerBlock pieces 10 704 32 = true := by decide +kernel
#time private theorem cell10_23 : integerBlock pieces 10 736 32 = true := by decide +kernel
#time private theorem cell10_24 : integerBlock pieces 10 768 32 = true := by decide +kernel
#time private theorem cell10_25 : integerBlock pieces 10 800 32 = true := by decide +kernel
#time private theorem cell10_26 : integerBlock pieces 10 832 32 = true := by decide +kernel
#time private theorem cell10_27 : integerBlock pieces 10 864 32 = true := by decide +kernel
#time private theorem cell10_28 : integerBlock pieces 10 896 32 = true := by decide +kernel
#time private theorem cell10_29 : integerBlock pieces 10 928 32 = true := by decide +kernel
#time private theorem cell10_30 : integerBlock pieces 10 960 32 = true := by decide +kernel
#time private theorem cell10_31 : integerBlock pieces 10 992 32 = true := by decide +kernel
#time private theorem cell10_32 : integerBlock pieces 10 1024 32 = true := by decide +kernel
#time private theorem cell10_33 : integerBlock pieces 10 1056 32 = true := by decide +kernel
#time private theorem cell10_34 : integerBlock pieces 10 1088 32 = true := by decide +kernel
#time private theorem cell10_35 : integerBlock pieces 10 1120 32 = true := by decide +kernel
#time private theorem cell10_36 : integerBlock pieces 10 1152 32 = true := by decide +kernel
#time private theorem cell10_37 : integerBlock pieces 10 1184 32 = true := by decide +kernel
#time private theorem cell10_38 : integerBlock pieces 10 1216 32 = true := by decide +kernel
#time private theorem cell10_39 : integerBlock pieces 10 1248 32 = true := by decide +kernel
#time private theorem cell10_40 : integerBlock pieces 10 1280 32 = true := by decide +kernel
#time private theorem cell10_41 : integerBlock pieces 10 1312 32 = true := by decide +kernel
#time private theorem cell10_42 : integerBlock pieces 10 1344 32 = true := by decide +kernel
#time private theorem cell10_43 : integerBlock pieces 10 1376 32 = true := by decide +kernel
#time private theorem cell10_44 : integerBlock pieces 10 1408 32 = true := by decide +kernel
#time private theorem cell10_45 : integerBlock pieces 10 1440 32 = true := by decide +kernel
#time private theorem cell10_46 : integerBlock pieces 10 1472 32 = true := by decide +kernel
#time private theorem cell10_47 : integerBlock pieces 10 1504 32 = true := by decide +kernel

private theorem blocks10 : ∀ b : Fin 48, integerBlock pieces 10 (32*b.val) 32 = true
  | ⟨0,_⟩ => cell10_0
  | ⟨1,_⟩ => cell10_1
  | ⟨2,_⟩ => cell10_2
  | ⟨3,_⟩ => cell10_3
  | ⟨4,_⟩ => cell10_4
  | ⟨5,_⟩ => cell10_5
  | ⟨6,_⟩ => cell10_6
  | ⟨7,_⟩ => cell10_7
  | ⟨8,_⟩ => cell10_8
  | ⟨9,_⟩ => cell10_9
  | ⟨10,_⟩ => cell10_10
  | ⟨11,_⟩ => cell10_11
  | ⟨12,_⟩ => cell10_12
  | ⟨13,_⟩ => cell10_13
  | ⟨14,_⟩ => cell10_14
  | ⟨15,_⟩ => cell10_15
  | ⟨16,_⟩ => cell10_16
  | ⟨17,_⟩ => cell10_17
  | ⟨18,_⟩ => cell10_18
  | ⟨19,_⟩ => cell10_19
  | ⟨20,_⟩ => cell10_20
  | ⟨21,_⟩ => cell10_21
  | ⟨22,_⟩ => cell10_22
  | ⟨23,_⟩ => cell10_23
  | ⟨24,_⟩ => cell10_24
  | ⟨25,_⟩ => cell10_25
  | ⟨26,_⟩ => cell10_26
  | ⟨27,_⟩ => cell10_27
  | ⟨28,_⟩ => cell10_28
  | ⟨29,_⟩ => cell10_29
  | ⟨30,_⟩ => cell10_30
  | ⟨31,_⟩ => cell10_31
  | ⟨32,_⟩ => cell10_32
  | ⟨33,_⟩ => cell10_33
  | ⟨34,_⟩ => cell10_34
  | ⟨35,_⟩ => cell10_35
  | ⟨36,_⟩ => cell10_36
  | ⟨37,_⟩ => cell10_37
  | ⟨38,_⟩ => cell10_38
  | ⟨39,_⟩ => cell10_39
  | ⟨40,_⟩ => cell10_40
  | ⟨41,_⟩ => cell10_41
  | ⟨42,_⟩ => cell10_42
  | ⟨43,_⟩ => cell10_43
  | ⟨44,_⟩ => cell10_44
  | ⟨45,_⟩ => cell10_45
  | ⟨46,_⟩ => cell10_46
  | ⟨47,_⟩ => cell10_47
  | ⟨b+48,h⟩ => by omega

theorem valid10 (j : Fin (12*coarse)) : CellOK pieces 10 j := by
  have hj : j.val < 1536 := j.isLt
  have hb := blocks10 ⟨j.val/32,by omega⟩
  have h := integerBlock_sound pieces 10 (32*(j.val/32)) 32 hb (j.val%32) (by omega)
  simpa only [Nat.div_add_mod] using h

end LegendreP2.Proofs.H27a.Price
