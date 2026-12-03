import LegendreP2.Proofs.H27a.PriceData
import LegendreP2.Proofs.H27a.PriceInteger
/-! S8/S7. Check the piecewise quadratic inequalities on layers 11–13. -/
namespace LegendreP2.Proofs.H27a.Price
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

#time private theorem cell11_0 : integerBlock pieces 11 0 32 = true := by decide +kernel
#time private theorem cell11_1 : integerBlock pieces 11 32 32 = true := by decide +kernel
#time private theorem cell11_2 : integerBlock pieces 11 64 32 = true := by decide +kernel
#time private theorem cell11_3 : integerBlock pieces 11 96 32 = true := by decide +kernel
#time private theorem cell11_4 : integerBlock pieces 11 128 32 = true := by decide +kernel
#time private theorem cell11_5 : integerBlock pieces 11 160 32 = true := by decide +kernel
#time private theorem cell11_6 : integerBlock pieces 11 192 32 = true := by decide +kernel
#time private theorem cell11_7 : integerBlock pieces 11 224 32 = true := by decide +kernel
#time private theorem cell11_8 : integerBlock pieces 11 256 32 = true := by decide +kernel
#time private theorem cell11_9 : integerBlock pieces 11 288 32 = true := by decide +kernel
#time private theorem cell11_10 : integerBlock pieces 11 320 32 = true := by decide +kernel
#time private theorem cell11_11 : integerBlock pieces 11 352 32 = true := by decide +kernel
#time private theorem cell11_12 : integerBlock pieces 11 384 32 = true := by decide +kernel
#time private theorem cell11_13 : integerBlock pieces 11 416 32 = true := by decide +kernel
#time private theorem cell11_14 : integerBlock pieces 11 448 32 = true := by decide +kernel
#time private theorem cell11_15 : integerBlock pieces 11 480 32 = true := by decide +kernel
#time private theorem cell11_16 : integerBlock pieces 11 512 32 = true := by decide +kernel
#time private theorem cell11_17 : integerBlock pieces 11 544 32 = true := by decide +kernel
#time private theorem cell11_18 : integerBlock pieces 11 576 32 = true := by decide +kernel
#time private theorem cell11_19 : integerBlock pieces 11 608 32 = true := by decide +kernel
#time private theorem cell11_20 : integerBlock pieces 11 640 32 = true := by decide +kernel
#time private theorem cell11_21 : integerBlock pieces 11 672 32 = true := by decide +kernel
#time private theorem cell11_22 : integerBlock pieces 11 704 32 = true := by decide +kernel
#time private theorem cell11_23 : integerBlock pieces 11 736 32 = true := by decide +kernel
#time private theorem cell11_24 : integerBlock pieces 11 768 32 = true := by decide +kernel
#time private theorem cell11_25 : integerBlock pieces 11 800 32 = true := by decide +kernel
#time private theorem cell11_26 : integerBlock pieces 11 832 32 = true := by decide +kernel
#time private theorem cell11_27 : integerBlock pieces 11 864 32 = true := by decide +kernel
#time private theorem cell11_28 : integerBlock pieces 11 896 32 = true := by decide +kernel
#time private theorem cell11_29 : integerBlock pieces 11 928 32 = true := by decide +kernel
#time private theorem cell11_30 : integerBlock pieces 11 960 32 = true := by decide +kernel
#time private theorem cell11_31 : integerBlock pieces 11 992 32 = true := by decide +kernel
#time private theorem cell11_32 : integerBlock pieces 11 1024 32 = true := by decide +kernel
#time private theorem cell11_33 : integerBlock pieces 11 1056 32 = true := by decide +kernel
#time private theorem cell11_34 : integerBlock pieces 11 1088 32 = true := by decide +kernel
#time private theorem cell11_35 : integerBlock pieces 11 1120 32 = true := by decide +kernel
#time private theorem cell11_36 : integerBlock pieces 11 1152 32 = true := by decide +kernel
#time private theorem cell11_37 : integerBlock pieces 11 1184 32 = true := by decide +kernel
#time private theorem cell11_38 : integerBlock pieces 11 1216 32 = true := by decide +kernel
#time private theorem cell11_39 : integerBlock pieces 11 1248 32 = true := by decide +kernel
#time private theorem cell11_40 : integerBlock pieces 11 1280 32 = true := by decide +kernel
#time private theorem cell11_41 : integerBlock pieces 11 1312 32 = true := by decide +kernel
#time private theorem cell11_42 : integerBlock pieces 11 1344 32 = true := by decide +kernel
#time private theorem cell11_43 : integerBlock pieces 11 1376 32 = true := by decide +kernel
#time private theorem cell11_44 : integerBlock pieces 11 1408 32 = true := by decide +kernel
#time private theorem cell11_45 : integerBlock pieces 11 1440 32 = true := by decide +kernel
#time private theorem cell11_46 : integerBlock pieces 11 1472 32 = true := by decide +kernel
#time private theorem cell11_47 : integerBlock pieces 11 1504 32 = true := by decide +kernel
#time private theorem cell11_48 : integerBlock pieces 11 1536 32 = true := by decide +kernel
#time private theorem cell11_49 : integerBlock pieces 11 1568 32 = true := by decide +kernel
#time private theorem cell11_50 : integerBlock pieces 11 1600 32 = true := by decide +kernel
#time private theorem cell11_51 : integerBlock pieces 11 1632 32 = true := by decide +kernel

private theorem blocks11 : ∀ b : Fin 52, integerBlock pieces 11 (32*b.val) 32 = true
  | ⟨0,_⟩ => cell11_0
  | ⟨1,_⟩ => cell11_1
  | ⟨2,_⟩ => cell11_2
  | ⟨3,_⟩ => cell11_3
  | ⟨4,_⟩ => cell11_4
  | ⟨5,_⟩ => cell11_5
  | ⟨6,_⟩ => cell11_6
  | ⟨7,_⟩ => cell11_7
  | ⟨8,_⟩ => cell11_8
  | ⟨9,_⟩ => cell11_9
  | ⟨10,_⟩ => cell11_10
  | ⟨11,_⟩ => cell11_11
  | ⟨12,_⟩ => cell11_12
  | ⟨13,_⟩ => cell11_13
  | ⟨14,_⟩ => cell11_14
  | ⟨15,_⟩ => cell11_15
  | ⟨16,_⟩ => cell11_16
  | ⟨17,_⟩ => cell11_17
  | ⟨18,_⟩ => cell11_18
  | ⟨19,_⟩ => cell11_19
  | ⟨20,_⟩ => cell11_20
  | ⟨21,_⟩ => cell11_21
  | ⟨22,_⟩ => cell11_22
  | ⟨23,_⟩ => cell11_23
  | ⟨24,_⟩ => cell11_24
  | ⟨25,_⟩ => cell11_25
  | ⟨26,_⟩ => cell11_26
  | ⟨27,_⟩ => cell11_27
  | ⟨28,_⟩ => cell11_28
  | ⟨29,_⟩ => cell11_29
  | ⟨30,_⟩ => cell11_30
  | ⟨31,_⟩ => cell11_31
  | ⟨32,_⟩ => cell11_32
  | ⟨33,_⟩ => cell11_33
  | ⟨34,_⟩ => cell11_34
  | ⟨35,_⟩ => cell11_35
  | ⟨36,_⟩ => cell11_36
  | ⟨37,_⟩ => cell11_37
  | ⟨38,_⟩ => cell11_38
  | ⟨39,_⟩ => cell11_39
  | ⟨40,_⟩ => cell11_40
  | ⟨41,_⟩ => cell11_41
  | ⟨42,_⟩ => cell11_42
  | ⟨43,_⟩ => cell11_43
  | ⟨44,_⟩ => cell11_44
  | ⟨45,_⟩ => cell11_45
  | ⟨46,_⟩ => cell11_46
  | ⟨47,_⟩ => cell11_47
  | ⟨48,_⟩ => cell11_48
  | ⟨49,_⟩ => cell11_49
  | ⟨50,_⟩ => cell11_50
  | ⟨51,_⟩ => cell11_51
  | ⟨b+52,h⟩ => by omega

theorem valid11 (j : Fin (13*coarse)) : CellOK pieces 11 j := by
  have hj : j.val < 1664 := j.isLt
  have hb := blocks11 ⟨j.val/32,by omega⟩
  have h := integerBlock_sound pieces 11 (32*(j.val/32)) 32 hb (j.val%32) (by omega)
  simpa only [Nat.div_add_mod] using h

#time private theorem cell12_0 : integerBlock pieces 12 0 32 = true := by decide +kernel
#time private theorem cell12_1 : integerBlock pieces 12 32 32 = true := by decide +kernel
#time private theorem cell12_2 : integerBlock pieces 12 64 32 = true := by decide +kernel
#time private theorem cell12_3 : integerBlock pieces 12 96 32 = true := by decide +kernel
#time private theorem cell12_4 : integerBlock pieces 12 128 32 = true := by decide +kernel
#time private theorem cell12_5 : integerBlock pieces 12 160 32 = true := by decide +kernel
#time private theorem cell12_6 : integerBlock pieces 12 192 32 = true := by decide +kernel
#time private theorem cell12_7 : integerBlock pieces 12 224 32 = true := by decide +kernel
#time private theorem cell12_8 : integerBlock pieces 12 256 32 = true := by decide +kernel
#time private theorem cell12_9 : integerBlock pieces 12 288 32 = true := by decide +kernel
#time private theorem cell12_10 : integerBlock pieces 12 320 32 = true := by decide +kernel
#time private theorem cell12_11 : integerBlock pieces 12 352 32 = true := by decide +kernel
#time private theorem cell12_12 : integerBlock pieces 12 384 32 = true := by decide +kernel
#time private theorem cell12_13 : integerBlock pieces 12 416 32 = true := by decide +kernel
#time private theorem cell12_14 : integerBlock pieces 12 448 32 = true := by decide +kernel
#time private theorem cell12_15 : integerBlock pieces 12 480 32 = true := by decide +kernel
#time private theorem cell12_16 : integerBlock pieces 12 512 32 = true := by decide +kernel
#time private theorem cell12_17 : integerBlock pieces 12 544 32 = true := by decide +kernel
#time private theorem cell12_18 : integerBlock pieces 12 576 32 = true := by decide +kernel
#time private theorem cell12_19 : integerBlock pieces 12 608 32 = true := by decide +kernel
#time private theorem cell12_20 : integerBlock pieces 12 640 32 = true := by decide +kernel
#time private theorem cell12_21 : integerBlock pieces 12 672 32 = true := by decide +kernel
#time private theorem cell12_22 : integerBlock pieces 12 704 32 = true := by decide +kernel
#time private theorem cell12_23 : integerBlock pieces 12 736 32 = true := by decide +kernel
#time private theorem cell12_24 : integerBlock pieces 12 768 32 = true := by decide +kernel
#time private theorem cell12_25 : integerBlock pieces 12 800 32 = true := by decide +kernel
#time private theorem cell12_26 : integerBlock pieces 12 832 32 = true := by decide +kernel
#time private theorem cell12_27 : integerBlock pieces 12 864 32 = true := by decide +kernel
#time private theorem cell12_28 : integerBlock pieces 12 896 32 = true := by decide +kernel
#time private theorem cell12_29 : integerBlock pieces 12 928 32 = true := by decide +kernel
#time private theorem cell12_30 : integerBlock pieces 12 960 32 = true := by decide +kernel
#time private theorem cell12_31 : integerBlock pieces 12 992 32 = true := by decide +kernel
#time private theorem cell12_32 : integerBlock pieces 12 1024 32 = true := by decide +kernel
#time private theorem cell12_33 : integerBlock pieces 12 1056 32 = true := by decide +kernel
#time private theorem cell12_34 : integerBlock pieces 12 1088 32 = true := by decide +kernel
#time private theorem cell12_35 : integerBlock pieces 12 1120 32 = true := by decide +kernel
#time private theorem cell12_36 : integerBlock pieces 12 1152 32 = true := by decide +kernel
#time private theorem cell12_37 : integerBlock pieces 12 1184 32 = true := by decide +kernel
#time private theorem cell12_38 : integerBlock pieces 12 1216 32 = true := by decide +kernel
#time private theorem cell12_39 : integerBlock pieces 12 1248 32 = true := by decide +kernel
#time private theorem cell12_40 : integerBlock pieces 12 1280 32 = true := by decide +kernel
#time private theorem cell12_41 : integerBlock pieces 12 1312 32 = true := by decide +kernel
#time private theorem cell12_42 : integerBlock pieces 12 1344 32 = true := by decide +kernel
#time private theorem cell12_43 : integerBlock pieces 12 1376 32 = true := by decide +kernel
#time private theorem cell12_44 : integerBlock pieces 12 1408 32 = true := by decide +kernel
#time private theorem cell12_45 : integerBlock pieces 12 1440 32 = true := by decide +kernel
#time private theorem cell12_46 : integerBlock pieces 12 1472 32 = true := by decide +kernel
#time private theorem cell12_47 : integerBlock pieces 12 1504 32 = true := by decide +kernel
#time private theorem cell12_48 : integerBlock pieces 12 1536 32 = true := by decide +kernel
#time private theorem cell12_49 : integerBlock pieces 12 1568 32 = true := by decide +kernel
#time private theorem cell12_50 : integerBlock pieces 12 1600 32 = true := by decide +kernel
#time private theorem cell12_51 : integerBlock pieces 12 1632 32 = true := by decide +kernel
#time private theorem cell12_52 : integerBlock pieces 12 1664 32 = true := by decide +kernel
#time private theorem cell12_53 : integerBlock pieces 12 1696 32 = true := by decide +kernel
#time private theorem cell12_54 : integerBlock pieces 12 1728 32 = true := by decide +kernel
#time private theorem cell12_55 : integerBlock pieces 12 1760 32 = true := by decide +kernel

private theorem blocks12 : ∀ b : Fin 56, integerBlock pieces 12 (32*b.val) 32 = true
  | ⟨0,_⟩ => cell12_0
  | ⟨1,_⟩ => cell12_1
  | ⟨2,_⟩ => cell12_2
  | ⟨3,_⟩ => cell12_3
  | ⟨4,_⟩ => cell12_4
  | ⟨5,_⟩ => cell12_5
  | ⟨6,_⟩ => cell12_6
  | ⟨7,_⟩ => cell12_7
  | ⟨8,_⟩ => cell12_8
  | ⟨9,_⟩ => cell12_9
  | ⟨10,_⟩ => cell12_10
  | ⟨11,_⟩ => cell12_11
  | ⟨12,_⟩ => cell12_12
  | ⟨13,_⟩ => cell12_13
  | ⟨14,_⟩ => cell12_14
  | ⟨15,_⟩ => cell12_15
  | ⟨16,_⟩ => cell12_16
  | ⟨17,_⟩ => cell12_17
  | ⟨18,_⟩ => cell12_18
  | ⟨19,_⟩ => cell12_19
  | ⟨20,_⟩ => cell12_20
  | ⟨21,_⟩ => cell12_21
  | ⟨22,_⟩ => cell12_22
  | ⟨23,_⟩ => cell12_23
  | ⟨24,_⟩ => cell12_24
  | ⟨25,_⟩ => cell12_25
  | ⟨26,_⟩ => cell12_26
  | ⟨27,_⟩ => cell12_27
  | ⟨28,_⟩ => cell12_28
  | ⟨29,_⟩ => cell12_29
  | ⟨30,_⟩ => cell12_30
  | ⟨31,_⟩ => cell12_31
  | ⟨32,_⟩ => cell12_32
  | ⟨33,_⟩ => cell12_33
  | ⟨34,_⟩ => cell12_34
  | ⟨35,_⟩ => cell12_35
  | ⟨36,_⟩ => cell12_36
  | ⟨37,_⟩ => cell12_37
  | ⟨38,_⟩ => cell12_38
  | ⟨39,_⟩ => cell12_39
  | ⟨40,_⟩ => cell12_40
  | ⟨41,_⟩ => cell12_41
  | ⟨42,_⟩ => cell12_42
  | ⟨43,_⟩ => cell12_43
  | ⟨44,_⟩ => cell12_44
  | ⟨45,_⟩ => cell12_45
  | ⟨46,_⟩ => cell12_46
  | ⟨47,_⟩ => cell12_47
  | ⟨48,_⟩ => cell12_48
  | ⟨49,_⟩ => cell12_49
  | ⟨50,_⟩ => cell12_50
  | ⟨51,_⟩ => cell12_51
  | ⟨52,_⟩ => cell12_52
  | ⟨53,_⟩ => cell12_53
  | ⟨54,_⟩ => cell12_54
  | ⟨55,_⟩ => cell12_55
  | ⟨b+56,h⟩ => by omega

theorem valid12 (j : Fin (14*coarse)) : CellOK pieces 12 j := by
  have hj : j.val < 1792 := j.isLt
  have hb := blocks12 ⟨j.val/32,by omega⟩
  have h := integerBlock_sound pieces 12 (32*(j.val/32)) 32 hb (j.val%32) (by omega)
  simpa only [Nat.div_add_mod] using h

#time private theorem cell13_0 : integerBlock pieces 13 0 32 = true := by decide +kernel
#time private theorem cell13_1 : integerBlock pieces 13 32 32 = true := by decide +kernel
#time private theorem cell13_2 : integerBlock pieces 13 64 32 = true := by decide +kernel
#time private theorem cell13_3 : integerBlock pieces 13 96 32 = true := by decide +kernel
#time private theorem cell13_4 : integerBlock pieces 13 128 32 = true := by decide +kernel
#time private theorem cell13_5 : integerBlock pieces 13 160 32 = true := by decide +kernel
#time private theorem cell13_6 : integerBlock pieces 13 192 32 = true := by decide +kernel
#time private theorem cell13_7 : integerBlock pieces 13 224 32 = true := by decide +kernel
#time private theorem cell13_8 : integerBlock pieces 13 256 32 = true := by decide +kernel
#time private theorem cell13_9 : integerBlock pieces 13 288 32 = true := by decide +kernel
#time private theorem cell13_10 : integerBlock pieces 13 320 32 = true := by decide +kernel
#time private theorem cell13_11 : integerBlock pieces 13 352 32 = true := by decide +kernel
#time private theorem cell13_12 : integerBlock pieces 13 384 32 = true := by decide +kernel
#time private theorem cell13_13 : integerBlock pieces 13 416 32 = true := by decide +kernel
#time private theorem cell13_14 : integerBlock pieces 13 448 32 = true := by decide +kernel
#time private theorem cell13_15 : integerBlock pieces 13 480 32 = true := by decide +kernel
#time private theorem cell13_16 : integerBlock pieces 13 512 32 = true := by decide +kernel
#time private theorem cell13_17 : integerBlock pieces 13 544 32 = true := by decide +kernel
#time private theorem cell13_18 : integerBlock pieces 13 576 32 = true := by decide +kernel
#time private theorem cell13_19 : integerBlock pieces 13 608 32 = true := by decide +kernel
#time private theorem cell13_20 : integerBlock pieces 13 640 32 = true := by decide +kernel
#time private theorem cell13_21 : integerBlock pieces 13 672 32 = true := by decide +kernel
#time private theorem cell13_22 : integerBlock pieces 13 704 32 = true := by decide +kernel
#time private theorem cell13_23 : integerBlock pieces 13 736 32 = true := by decide +kernel
#time private theorem cell13_24 : integerBlock pieces 13 768 32 = true := by decide +kernel
#time private theorem cell13_25 : integerBlock pieces 13 800 32 = true := by decide +kernel
#time private theorem cell13_26 : integerBlock pieces 13 832 32 = true := by decide +kernel
#time private theorem cell13_27 : integerBlock pieces 13 864 32 = true := by decide +kernel
#time private theorem cell13_28 : integerBlock pieces 13 896 32 = true := by decide +kernel
#time private theorem cell13_29 : integerBlock pieces 13 928 32 = true := by decide +kernel
#time private theorem cell13_30 : integerBlock pieces 13 960 32 = true := by decide +kernel
#time private theorem cell13_31 : integerBlock pieces 13 992 32 = true := by decide +kernel
#time private theorem cell13_32 : integerBlock pieces 13 1024 32 = true := by decide +kernel
#time private theorem cell13_33 : integerBlock pieces 13 1056 32 = true := by decide +kernel
#time private theorem cell13_34 : integerBlock pieces 13 1088 32 = true := by decide +kernel
#time private theorem cell13_35 : integerBlock pieces 13 1120 32 = true := by decide +kernel
#time private theorem cell13_36 : integerBlock pieces 13 1152 32 = true := by decide +kernel
#time private theorem cell13_37 : integerBlock pieces 13 1184 32 = true := by decide +kernel
#time private theorem cell13_38 : integerBlock pieces 13 1216 32 = true := by decide +kernel
#time private theorem cell13_39 : integerBlock pieces 13 1248 32 = true := by decide +kernel
#time private theorem cell13_40 : integerBlock pieces 13 1280 32 = true := by decide +kernel
#time private theorem cell13_41 : integerBlock pieces 13 1312 32 = true := by decide +kernel
#time private theorem cell13_42 : integerBlock pieces 13 1344 32 = true := by decide +kernel
#time private theorem cell13_43 : integerBlock pieces 13 1376 32 = true := by decide +kernel
#time private theorem cell13_44 : integerBlock pieces 13 1408 32 = true := by decide +kernel
#time private theorem cell13_45 : integerBlock pieces 13 1440 32 = true := by decide +kernel
#time private theorem cell13_46 : integerBlock pieces 13 1472 32 = true := by decide +kernel
#time private theorem cell13_47 : integerBlock pieces 13 1504 32 = true := by decide +kernel
#time private theorem cell13_48 : integerBlock pieces 13 1536 32 = true := by decide +kernel
#time private theorem cell13_49 : integerBlock pieces 13 1568 32 = true := by decide +kernel
#time private theorem cell13_50 : integerBlock pieces 13 1600 32 = true := by decide +kernel
#time private theorem cell13_51 : integerBlock pieces 13 1632 32 = true := by decide +kernel
#time private theorem cell13_52 : integerBlock pieces 13 1664 32 = true := by decide +kernel
#time private theorem cell13_53 : integerBlock pieces 13 1696 32 = true := by decide +kernel
#time private theorem cell13_54 : integerBlock pieces 13 1728 32 = true := by decide +kernel
#time private theorem cell13_55 : integerBlock pieces 13 1760 32 = true := by decide +kernel
#time private theorem cell13_56 : integerBlock pieces 13 1792 32 = true := by decide +kernel
#time private theorem cell13_57 : integerBlock pieces 13 1824 32 = true := by decide +kernel
#time private theorem cell13_58 : integerBlock pieces 13 1856 32 = true := by decide +kernel
#time private theorem cell13_59 : integerBlock pieces 13 1888 32 = true := by decide +kernel

private theorem blocks13 : ∀ b : Fin 60, integerBlock pieces 13 (32*b.val) 32 = true
  | ⟨0,_⟩ => cell13_0
  | ⟨1,_⟩ => cell13_1
  | ⟨2,_⟩ => cell13_2
  | ⟨3,_⟩ => cell13_3
  | ⟨4,_⟩ => cell13_4
  | ⟨5,_⟩ => cell13_5
  | ⟨6,_⟩ => cell13_6
  | ⟨7,_⟩ => cell13_7
  | ⟨8,_⟩ => cell13_8
  | ⟨9,_⟩ => cell13_9
  | ⟨10,_⟩ => cell13_10
  | ⟨11,_⟩ => cell13_11
  | ⟨12,_⟩ => cell13_12
  | ⟨13,_⟩ => cell13_13
  | ⟨14,_⟩ => cell13_14
  | ⟨15,_⟩ => cell13_15
  | ⟨16,_⟩ => cell13_16
  | ⟨17,_⟩ => cell13_17
  | ⟨18,_⟩ => cell13_18
  | ⟨19,_⟩ => cell13_19
  | ⟨20,_⟩ => cell13_20
  | ⟨21,_⟩ => cell13_21
  | ⟨22,_⟩ => cell13_22
  | ⟨23,_⟩ => cell13_23
  | ⟨24,_⟩ => cell13_24
  | ⟨25,_⟩ => cell13_25
  | ⟨26,_⟩ => cell13_26
  | ⟨27,_⟩ => cell13_27
  | ⟨28,_⟩ => cell13_28
  | ⟨29,_⟩ => cell13_29
  | ⟨30,_⟩ => cell13_30
  | ⟨31,_⟩ => cell13_31
  | ⟨32,_⟩ => cell13_32
  | ⟨33,_⟩ => cell13_33
  | ⟨34,_⟩ => cell13_34
  | ⟨35,_⟩ => cell13_35
  | ⟨36,_⟩ => cell13_36
  | ⟨37,_⟩ => cell13_37
  | ⟨38,_⟩ => cell13_38
  | ⟨39,_⟩ => cell13_39
  | ⟨40,_⟩ => cell13_40
  | ⟨41,_⟩ => cell13_41
  | ⟨42,_⟩ => cell13_42
  | ⟨43,_⟩ => cell13_43
  | ⟨44,_⟩ => cell13_44
  | ⟨45,_⟩ => cell13_45
  | ⟨46,_⟩ => cell13_46
  | ⟨47,_⟩ => cell13_47
  | ⟨48,_⟩ => cell13_48
  | ⟨49,_⟩ => cell13_49
  | ⟨50,_⟩ => cell13_50
  | ⟨51,_⟩ => cell13_51
  | ⟨52,_⟩ => cell13_52
  | ⟨53,_⟩ => cell13_53
  | ⟨54,_⟩ => cell13_54
  | ⟨55,_⟩ => cell13_55
  | ⟨56,_⟩ => cell13_56
  | ⟨57,_⟩ => cell13_57
  | ⟨58,_⟩ => cell13_58
  | ⟨59,_⟩ => cell13_59
  | ⟨b+60,h⟩ => by omega

theorem valid13 (j : Fin (15*coarse)) : CellOK pieces 13 j := by
  have hj : j.val < 1920 := j.isLt
  have hb := blocks13 ⟨j.val/32,by omega⟩
  have h := integerBlock_sound pieces 13 (32*(j.val/32)) 32 hb (j.val%32) (by omega)
  simpa only [Nat.div_add_mod] using h

end LegendreP2.Proofs.H27a.Price
