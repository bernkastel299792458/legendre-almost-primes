import LegendreP2.Proofs.H27a.PriceData
import LegendreP2.Proofs.H27a.PriceInteger
/-! S8/S7. Check the piecewise quadratic inequalities on layers 14–16. -/
namespace LegendreP2.Proofs.H27a.Price
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

#time private theorem cell14_0 : integerBlock pieces 14 0 32 = true := by decide +kernel
#time private theorem cell14_1 : integerBlock pieces 14 32 32 = true := by decide +kernel
#time private theorem cell14_2 : integerBlock pieces 14 64 32 = true := by decide +kernel
#time private theorem cell14_3 : integerBlock pieces 14 96 32 = true := by decide +kernel
#time private theorem cell14_4 : integerBlock pieces 14 128 32 = true := by decide +kernel
#time private theorem cell14_5 : integerBlock pieces 14 160 32 = true := by decide +kernel
#time private theorem cell14_6 : integerBlock pieces 14 192 32 = true := by decide +kernel
#time private theorem cell14_7 : integerBlock pieces 14 224 32 = true := by decide +kernel
#time private theorem cell14_8 : integerBlock pieces 14 256 32 = true := by decide +kernel
#time private theorem cell14_9 : integerBlock pieces 14 288 32 = true := by decide +kernel
#time private theorem cell14_10 : integerBlock pieces 14 320 32 = true := by decide +kernel
#time private theorem cell14_11 : integerBlock pieces 14 352 32 = true := by decide +kernel
#time private theorem cell14_12 : integerBlock pieces 14 384 32 = true := by decide +kernel
#time private theorem cell14_13 : integerBlock pieces 14 416 32 = true := by decide +kernel
#time private theorem cell14_14 : integerBlock pieces 14 448 32 = true := by decide +kernel
#time private theorem cell14_15 : integerBlock pieces 14 480 32 = true := by decide +kernel
#time private theorem cell14_16 : integerBlock pieces 14 512 32 = true := by decide +kernel
#time private theorem cell14_17 : integerBlock pieces 14 544 32 = true := by decide +kernel
#time private theorem cell14_18 : integerBlock pieces 14 576 32 = true := by decide +kernel
#time private theorem cell14_19 : integerBlock pieces 14 608 32 = true := by decide +kernel
#time private theorem cell14_20 : integerBlock pieces 14 640 32 = true := by decide +kernel
#time private theorem cell14_21 : integerBlock pieces 14 672 32 = true := by decide +kernel
#time private theorem cell14_22 : integerBlock pieces 14 704 32 = true := by decide +kernel
#time private theorem cell14_23 : integerBlock pieces 14 736 32 = true := by decide +kernel
#time private theorem cell14_24 : integerBlock pieces 14 768 32 = true := by decide +kernel
#time private theorem cell14_25 : integerBlock pieces 14 800 32 = true := by decide +kernel
#time private theorem cell14_26 : integerBlock pieces 14 832 32 = true := by decide +kernel
#time private theorem cell14_27 : integerBlock pieces 14 864 32 = true := by decide +kernel
#time private theorem cell14_28 : integerBlock pieces 14 896 32 = true := by decide +kernel
#time private theorem cell14_29 : integerBlock pieces 14 928 32 = true := by decide +kernel
#time private theorem cell14_30 : integerBlock pieces 14 960 32 = true := by decide +kernel
#time private theorem cell14_31 : integerBlock pieces 14 992 32 = true := by decide +kernel
#time private theorem cell14_32 : integerBlock pieces 14 1024 32 = true := by decide +kernel
#time private theorem cell14_33 : integerBlock pieces 14 1056 32 = true := by decide +kernel
#time private theorem cell14_34 : integerBlock pieces 14 1088 32 = true := by decide +kernel
#time private theorem cell14_35 : integerBlock pieces 14 1120 32 = true := by decide +kernel
#time private theorem cell14_36 : integerBlock pieces 14 1152 32 = true := by decide +kernel
#time private theorem cell14_37 : integerBlock pieces 14 1184 32 = true := by decide +kernel
#time private theorem cell14_38 : integerBlock pieces 14 1216 32 = true := by decide +kernel
#time private theorem cell14_39 : integerBlock pieces 14 1248 32 = true := by decide +kernel
#time private theorem cell14_40 : integerBlock pieces 14 1280 32 = true := by decide +kernel
#time private theorem cell14_41 : integerBlock pieces 14 1312 32 = true := by decide +kernel
#time private theorem cell14_42 : integerBlock pieces 14 1344 32 = true := by decide +kernel
#time private theorem cell14_43 : integerBlock pieces 14 1376 32 = true := by decide +kernel
#time private theorem cell14_44 : integerBlock pieces 14 1408 32 = true := by decide +kernel
#time private theorem cell14_45 : integerBlock pieces 14 1440 32 = true := by decide +kernel
#time private theorem cell14_46 : integerBlock pieces 14 1472 32 = true := by decide +kernel
#time private theorem cell14_47 : integerBlock pieces 14 1504 32 = true := by decide +kernel
#time private theorem cell14_48 : integerBlock pieces 14 1536 32 = true := by decide +kernel
#time private theorem cell14_49 : integerBlock pieces 14 1568 32 = true := by decide +kernel
#time private theorem cell14_50 : integerBlock pieces 14 1600 32 = true := by decide +kernel
#time private theorem cell14_51 : integerBlock pieces 14 1632 32 = true := by decide +kernel
#time private theorem cell14_52 : integerBlock pieces 14 1664 32 = true := by decide +kernel
#time private theorem cell14_53 : integerBlock pieces 14 1696 32 = true := by decide +kernel
#time private theorem cell14_54 : integerBlock pieces 14 1728 32 = true := by decide +kernel
#time private theorem cell14_55 : integerBlock pieces 14 1760 32 = true := by decide +kernel
#time private theorem cell14_56 : integerBlock pieces 14 1792 32 = true := by decide +kernel
#time private theorem cell14_57 : integerBlock pieces 14 1824 32 = true := by decide +kernel
#time private theorem cell14_58 : integerBlock pieces 14 1856 32 = true := by decide +kernel
#time private theorem cell14_59 : integerBlock pieces 14 1888 32 = true := by decide +kernel
#time private theorem cell14_60 : integerBlock pieces 14 1920 32 = true := by decide +kernel
#time private theorem cell14_61 : integerBlock pieces 14 1952 32 = true := by decide +kernel
#time private theorem cell14_62 : integerBlock pieces 14 1984 32 = true := by decide +kernel
#time private theorem cell14_63 : integerBlock pieces 14 2016 32 = true := by decide +kernel

private theorem blocks14 : ∀ b : Fin 64, integerBlock pieces 14 (32*b.val) 32 = true
  | ⟨0,_⟩ => cell14_0
  | ⟨1,_⟩ => cell14_1
  | ⟨2,_⟩ => cell14_2
  | ⟨3,_⟩ => cell14_3
  | ⟨4,_⟩ => cell14_4
  | ⟨5,_⟩ => cell14_5
  | ⟨6,_⟩ => cell14_6
  | ⟨7,_⟩ => cell14_7
  | ⟨8,_⟩ => cell14_8
  | ⟨9,_⟩ => cell14_9
  | ⟨10,_⟩ => cell14_10
  | ⟨11,_⟩ => cell14_11
  | ⟨12,_⟩ => cell14_12
  | ⟨13,_⟩ => cell14_13
  | ⟨14,_⟩ => cell14_14
  | ⟨15,_⟩ => cell14_15
  | ⟨16,_⟩ => cell14_16
  | ⟨17,_⟩ => cell14_17
  | ⟨18,_⟩ => cell14_18
  | ⟨19,_⟩ => cell14_19
  | ⟨20,_⟩ => cell14_20
  | ⟨21,_⟩ => cell14_21
  | ⟨22,_⟩ => cell14_22
  | ⟨23,_⟩ => cell14_23
  | ⟨24,_⟩ => cell14_24
  | ⟨25,_⟩ => cell14_25
  | ⟨26,_⟩ => cell14_26
  | ⟨27,_⟩ => cell14_27
  | ⟨28,_⟩ => cell14_28
  | ⟨29,_⟩ => cell14_29
  | ⟨30,_⟩ => cell14_30
  | ⟨31,_⟩ => cell14_31
  | ⟨32,_⟩ => cell14_32
  | ⟨33,_⟩ => cell14_33
  | ⟨34,_⟩ => cell14_34
  | ⟨35,_⟩ => cell14_35
  | ⟨36,_⟩ => cell14_36
  | ⟨37,_⟩ => cell14_37
  | ⟨38,_⟩ => cell14_38
  | ⟨39,_⟩ => cell14_39
  | ⟨40,_⟩ => cell14_40
  | ⟨41,_⟩ => cell14_41
  | ⟨42,_⟩ => cell14_42
  | ⟨43,_⟩ => cell14_43
  | ⟨44,_⟩ => cell14_44
  | ⟨45,_⟩ => cell14_45
  | ⟨46,_⟩ => cell14_46
  | ⟨47,_⟩ => cell14_47
  | ⟨48,_⟩ => cell14_48
  | ⟨49,_⟩ => cell14_49
  | ⟨50,_⟩ => cell14_50
  | ⟨51,_⟩ => cell14_51
  | ⟨52,_⟩ => cell14_52
  | ⟨53,_⟩ => cell14_53
  | ⟨54,_⟩ => cell14_54
  | ⟨55,_⟩ => cell14_55
  | ⟨56,_⟩ => cell14_56
  | ⟨57,_⟩ => cell14_57
  | ⟨58,_⟩ => cell14_58
  | ⟨59,_⟩ => cell14_59
  | ⟨60,_⟩ => cell14_60
  | ⟨61,_⟩ => cell14_61
  | ⟨62,_⟩ => cell14_62
  | ⟨63,_⟩ => cell14_63
  | ⟨b+64,h⟩ => by omega

theorem valid14 (j : Fin (16*coarse)) : CellOK pieces 14 j := by
  have hj : j.val < 2048 := j.isLt
  have hb := blocks14 ⟨j.val/32,by omega⟩
  have h := integerBlock_sound pieces 14 (32*(j.val/32)) 32 hb (j.val%32) (by omega)
  simpa only [Nat.div_add_mod] using h

#time private theorem cell15_0 : integerBlock pieces 15 0 32 = true := by decide +kernel
#time private theorem cell15_1 : integerBlock pieces 15 32 32 = true := by decide +kernel
#time private theorem cell15_2 : integerBlock pieces 15 64 32 = true := by decide +kernel
#time private theorem cell15_3 : integerBlock pieces 15 96 32 = true := by decide +kernel
#time private theorem cell15_4 : integerBlock pieces 15 128 32 = true := by decide +kernel
#time private theorem cell15_5 : integerBlock pieces 15 160 32 = true := by decide +kernel
#time private theorem cell15_6 : integerBlock pieces 15 192 32 = true := by decide +kernel
#time private theorem cell15_7 : integerBlock pieces 15 224 32 = true := by decide +kernel
#time private theorem cell15_8 : integerBlock pieces 15 256 32 = true := by decide +kernel
#time private theorem cell15_9 : integerBlock pieces 15 288 32 = true := by decide +kernel
#time private theorem cell15_10 : integerBlock pieces 15 320 32 = true := by decide +kernel
#time private theorem cell15_11 : integerBlock pieces 15 352 32 = true := by decide +kernel
#time private theorem cell15_12 : integerBlock pieces 15 384 32 = true := by decide +kernel
#time private theorem cell15_13 : integerBlock pieces 15 416 32 = true := by decide +kernel
#time private theorem cell15_14 : integerBlock pieces 15 448 32 = true := by decide +kernel
#time private theorem cell15_15 : integerBlock pieces 15 480 32 = true := by decide +kernel
#time private theorem cell15_16 : integerBlock pieces 15 512 32 = true := by decide +kernel
#time private theorem cell15_17 : integerBlock pieces 15 544 32 = true := by decide +kernel
#time private theorem cell15_18 : integerBlock pieces 15 576 32 = true := by decide +kernel
#time private theorem cell15_19 : integerBlock pieces 15 608 32 = true := by decide +kernel
#time private theorem cell15_20 : integerBlock pieces 15 640 32 = true := by decide +kernel
#time private theorem cell15_21 : integerBlock pieces 15 672 32 = true := by decide +kernel
#time private theorem cell15_22 : integerBlock pieces 15 704 32 = true := by decide +kernel
#time private theorem cell15_23 : integerBlock pieces 15 736 32 = true := by decide +kernel
#time private theorem cell15_24 : integerBlock pieces 15 768 32 = true := by decide +kernel
#time private theorem cell15_25 : integerBlock pieces 15 800 32 = true := by decide +kernel
#time private theorem cell15_26 : integerBlock pieces 15 832 32 = true := by decide +kernel
#time private theorem cell15_27 : integerBlock pieces 15 864 32 = true := by decide +kernel
#time private theorem cell15_28 : integerBlock pieces 15 896 32 = true := by decide +kernel
#time private theorem cell15_29 : integerBlock pieces 15 928 32 = true := by decide +kernel
#time private theorem cell15_30 : integerBlock pieces 15 960 32 = true := by decide +kernel
#time private theorem cell15_31 : integerBlock pieces 15 992 32 = true := by decide +kernel
#time private theorem cell15_32 : integerBlock pieces 15 1024 32 = true := by decide +kernel
#time private theorem cell15_33 : integerBlock pieces 15 1056 32 = true := by decide +kernel
#time private theorem cell15_34 : integerBlock pieces 15 1088 32 = true := by decide +kernel
#time private theorem cell15_35 : integerBlock pieces 15 1120 32 = true := by decide +kernel
#time private theorem cell15_36 : integerBlock pieces 15 1152 32 = true := by decide +kernel
#time private theorem cell15_37 : integerBlock pieces 15 1184 32 = true := by decide +kernel
#time private theorem cell15_38 : integerBlock pieces 15 1216 32 = true := by decide +kernel
#time private theorem cell15_39 : integerBlock pieces 15 1248 32 = true := by decide +kernel
#time private theorem cell15_40 : integerBlock pieces 15 1280 32 = true := by decide +kernel
#time private theorem cell15_41 : integerBlock pieces 15 1312 32 = true := by decide +kernel
#time private theorem cell15_42 : integerBlock pieces 15 1344 32 = true := by decide +kernel
#time private theorem cell15_43 : integerBlock pieces 15 1376 32 = true := by decide +kernel
#time private theorem cell15_44 : integerBlock pieces 15 1408 32 = true := by decide +kernel
#time private theorem cell15_45 : integerBlock pieces 15 1440 32 = true := by decide +kernel
#time private theorem cell15_46 : integerBlock pieces 15 1472 32 = true := by decide +kernel
#time private theorem cell15_47 : integerBlock pieces 15 1504 32 = true := by decide +kernel
#time private theorem cell15_48 : integerBlock pieces 15 1536 32 = true := by decide +kernel
#time private theorem cell15_49 : integerBlock pieces 15 1568 32 = true := by decide +kernel
#time private theorem cell15_50 : integerBlock pieces 15 1600 32 = true := by decide +kernel
#time private theorem cell15_51 : integerBlock pieces 15 1632 32 = true := by decide +kernel
#time private theorem cell15_52 : integerBlock pieces 15 1664 32 = true := by decide +kernel
#time private theorem cell15_53 : integerBlock pieces 15 1696 32 = true := by decide +kernel
#time private theorem cell15_54 : integerBlock pieces 15 1728 32 = true := by decide +kernel
#time private theorem cell15_55 : integerBlock pieces 15 1760 32 = true := by decide +kernel
#time private theorem cell15_56 : integerBlock pieces 15 1792 32 = true := by decide +kernel
#time private theorem cell15_57 : integerBlock pieces 15 1824 32 = true := by decide +kernel
#time private theorem cell15_58 : integerBlock pieces 15 1856 32 = true := by decide +kernel
#time private theorem cell15_59 : integerBlock pieces 15 1888 32 = true := by decide +kernel
#time private theorem cell15_60 : integerBlock pieces 15 1920 32 = true := by decide +kernel
#time private theorem cell15_61 : integerBlock pieces 15 1952 32 = true := by decide +kernel
#time private theorem cell15_62 : integerBlock pieces 15 1984 32 = true := by decide +kernel
#time private theorem cell15_63 : integerBlock pieces 15 2016 32 = true := by decide +kernel
#time private theorem cell15_64 : integerBlock pieces 15 2048 32 = true := by decide +kernel
#time private theorem cell15_65 : integerBlock pieces 15 2080 32 = true := by decide +kernel
#time private theorem cell15_66 : integerBlock pieces 15 2112 32 = true := by decide +kernel
#time private theorem cell15_67 : integerBlock pieces 15 2144 32 = true := by decide +kernel

private theorem blocks15 : ∀ b : Fin 68, integerBlock pieces 15 (32*b.val) 32 = true
  | ⟨0,_⟩ => cell15_0
  | ⟨1,_⟩ => cell15_1
  | ⟨2,_⟩ => cell15_2
  | ⟨3,_⟩ => cell15_3
  | ⟨4,_⟩ => cell15_4
  | ⟨5,_⟩ => cell15_5
  | ⟨6,_⟩ => cell15_6
  | ⟨7,_⟩ => cell15_7
  | ⟨8,_⟩ => cell15_8
  | ⟨9,_⟩ => cell15_9
  | ⟨10,_⟩ => cell15_10
  | ⟨11,_⟩ => cell15_11
  | ⟨12,_⟩ => cell15_12
  | ⟨13,_⟩ => cell15_13
  | ⟨14,_⟩ => cell15_14
  | ⟨15,_⟩ => cell15_15
  | ⟨16,_⟩ => cell15_16
  | ⟨17,_⟩ => cell15_17
  | ⟨18,_⟩ => cell15_18
  | ⟨19,_⟩ => cell15_19
  | ⟨20,_⟩ => cell15_20
  | ⟨21,_⟩ => cell15_21
  | ⟨22,_⟩ => cell15_22
  | ⟨23,_⟩ => cell15_23
  | ⟨24,_⟩ => cell15_24
  | ⟨25,_⟩ => cell15_25
  | ⟨26,_⟩ => cell15_26
  | ⟨27,_⟩ => cell15_27
  | ⟨28,_⟩ => cell15_28
  | ⟨29,_⟩ => cell15_29
  | ⟨30,_⟩ => cell15_30
  | ⟨31,_⟩ => cell15_31
  | ⟨32,_⟩ => cell15_32
  | ⟨33,_⟩ => cell15_33
  | ⟨34,_⟩ => cell15_34
  | ⟨35,_⟩ => cell15_35
  | ⟨36,_⟩ => cell15_36
  | ⟨37,_⟩ => cell15_37
  | ⟨38,_⟩ => cell15_38
  | ⟨39,_⟩ => cell15_39
  | ⟨40,_⟩ => cell15_40
  | ⟨41,_⟩ => cell15_41
  | ⟨42,_⟩ => cell15_42
  | ⟨43,_⟩ => cell15_43
  | ⟨44,_⟩ => cell15_44
  | ⟨45,_⟩ => cell15_45
  | ⟨46,_⟩ => cell15_46
  | ⟨47,_⟩ => cell15_47
  | ⟨48,_⟩ => cell15_48
  | ⟨49,_⟩ => cell15_49
  | ⟨50,_⟩ => cell15_50
  | ⟨51,_⟩ => cell15_51
  | ⟨52,_⟩ => cell15_52
  | ⟨53,_⟩ => cell15_53
  | ⟨54,_⟩ => cell15_54
  | ⟨55,_⟩ => cell15_55
  | ⟨56,_⟩ => cell15_56
  | ⟨57,_⟩ => cell15_57
  | ⟨58,_⟩ => cell15_58
  | ⟨59,_⟩ => cell15_59
  | ⟨60,_⟩ => cell15_60
  | ⟨61,_⟩ => cell15_61
  | ⟨62,_⟩ => cell15_62
  | ⟨63,_⟩ => cell15_63
  | ⟨64,_⟩ => cell15_64
  | ⟨65,_⟩ => cell15_65
  | ⟨66,_⟩ => cell15_66
  | ⟨67,_⟩ => cell15_67
  | ⟨b+68,h⟩ => by omega

theorem valid15 (j : Fin (17*coarse)) : CellOK pieces 15 j := by
  have hj : j.val < 2176 := j.isLt
  have hb := blocks15 ⟨j.val/32,by omega⟩
  have h := integerBlock_sound pieces 15 (32*(j.val/32)) 32 hb (j.val%32) (by omega)
  simpa only [Nat.div_add_mod] using h

#time private theorem cell16_0 : integerBlock pieces 16 0 32 = true := by decide +kernel
#time private theorem cell16_1 : integerBlock pieces 16 32 32 = true := by decide +kernel
#time private theorem cell16_2 : integerBlock pieces 16 64 32 = true := by decide +kernel
#time private theorem cell16_3 : integerBlock pieces 16 96 32 = true := by decide +kernel
#time private theorem cell16_4 : integerBlock pieces 16 128 32 = true := by decide +kernel
#time private theorem cell16_5 : integerBlock pieces 16 160 32 = true := by decide +kernel
#time private theorem cell16_6 : integerBlock pieces 16 192 32 = true := by decide +kernel
#time private theorem cell16_7 : integerBlock pieces 16 224 32 = true := by decide +kernel
#time private theorem cell16_8 : integerBlock pieces 16 256 32 = true := by decide +kernel
#time private theorem cell16_9 : integerBlock pieces 16 288 32 = true := by decide +kernel
#time private theorem cell16_10 : integerBlock pieces 16 320 32 = true := by decide +kernel
#time private theorem cell16_11 : integerBlock pieces 16 352 32 = true := by decide +kernel
#time private theorem cell16_12 : integerBlock pieces 16 384 32 = true := by decide +kernel
#time private theorem cell16_13 : integerBlock pieces 16 416 32 = true := by decide +kernel
#time private theorem cell16_14 : integerBlock pieces 16 448 32 = true := by decide +kernel
#time private theorem cell16_15 : integerBlock pieces 16 480 32 = true := by decide +kernel
#time private theorem cell16_16 : integerBlock pieces 16 512 32 = true := by decide +kernel
#time private theorem cell16_17 : integerBlock pieces 16 544 32 = true := by decide +kernel
#time private theorem cell16_18 : integerBlock pieces 16 576 32 = true := by decide +kernel
#time private theorem cell16_19 : integerBlock pieces 16 608 32 = true := by decide +kernel
#time private theorem cell16_20 : integerBlock pieces 16 640 32 = true := by decide +kernel
#time private theorem cell16_21 : integerBlock pieces 16 672 32 = true := by decide +kernel
#time private theorem cell16_22 : integerBlock pieces 16 704 32 = true := by decide +kernel
#time private theorem cell16_23 : integerBlock pieces 16 736 32 = true := by decide +kernel
#time private theorem cell16_24 : integerBlock pieces 16 768 32 = true := by decide +kernel
#time private theorem cell16_25 : integerBlock pieces 16 800 32 = true := by decide +kernel
#time private theorem cell16_26 : integerBlock pieces 16 832 32 = true := by decide +kernel
#time private theorem cell16_27 : integerBlock pieces 16 864 32 = true := by decide +kernel
#time private theorem cell16_28 : integerBlock pieces 16 896 32 = true := by decide +kernel
#time private theorem cell16_29 : integerBlock pieces 16 928 32 = true := by decide +kernel
#time private theorem cell16_30 : integerBlock pieces 16 960 32 = true := by decide +kernel
#time private theorem cell16_31 : integerBlock pieces 16 992 32 = true := by decide +kernel
#time private theorem cell16_32 : integerBlock pieces 16 1024 32 = true := by decide +kernel
#time private theorem cell16_33 : integerBlock pieces 16 1056 32 = true := by decide +kernel
#time private theorem cell16_34 : integerBlock pieces 16 1088 32 = true := by decide +kernel
#time private theorem cell16_35 : integerBlock pieces 16 1120 32 = true := by decide +kernel
#time private theorem cell16_36 : integerBlock pieces 16 1152 32 = true := by decide +kernel
#time private theorem cell16_37 : integerBlock pieces 16 1184 32 = true := by decide +kernel
#time private theorem cell16_38 : integerBlock pieces 16 1216 32 = true := by decide +kernel
#time private theorem cell16_39 : integerBlock pieces 16 1248 32 = true := by decide +kernel
#time private theorem cell16_40 : integerBlock pieces 16 1280 32 = true := by decide +kernel
#time private theorem cell16_41 : integerBlock pieces 16 1312 32 = true := by decide +kernel
#time private theorem cell16_42 : integerBlock pieces 16 1344 32 = true := by decide +kernel
#time private theorem cell16_43 : integerBlock pieces 16 1376 32 = true := by decide +kernel
#time private theorem cell16_44 : integerBlock pieces 16 1408 32 = true := by decide +kernel
#time private theorem cell16_45 : integerBlock pieces 16 1440 32 = true := by decide +kernel
#time private theorem cell16_46 : integerBlock pieces 16 1472 32 = true := by decide +kernel
#time private theorem cell16_47 : integerBlock pieces 16 1504 32 = true := by decide +kernel
#time private theorem cell16_48 : integerBlock pieces 16 1536 32 = true := by decide +kernel
#time private theorem cell16_49 : integerBlock pieces 16 1568 32 = true := by decide +kernel
#time private theorem cell16_50 : integerBlock pieces 16 1600 32 = true := by decide +kernel
#time private theorem cell16_51 : integerBlock pieces 16 1632 32 = true := by decide +kernel
#time private theorem cell16_52 : integerBlock pieces 16 1664 32 = true := by decide +kernel
#time private theorem cell16_53 : integerBlock pieces 16 1696 32 = true := by decide +kernel
#time private theorem cell16_54 : integerBlock pieces 16 1728 32 = true := by decide +kernel
#time private theorem cell16_55 : integerBlock pieces 16 1760 32 = true := by decide +kernel
#time private theorem cell16_56 : integerBlock pieces 16 1792 32 = true := by decide +kernel
#time private theorem cell16_57 : integerBlock pieces 16 1824 32 = true := by decide +kernel
#time private theorem cell16_58 : integerBlock pieces 16 1856 32 = true := by decide +kernel
#time private theorem cell16_59 : integerBlock pieces 16 1888 32 = true := by decide +kernel
#time private theorem cell16_60 : integerBlock pieces 16 1920 32 = true := by decide +kernel
#time private theorem cell16_61 : integerBlock pieces 16 1952 32 = true := by decide +kernel
#time private theorem cell16_62 : integerBlock pieces 16 1984 32 = true := by decide +kernel
#time private theorem cell16_63 : integerBlock pieces 16 2016 32 = true := by decide +kernel
#time private theorem cell16_64 : integerBlock pieces 16 2048 32 = true := by decide +kernel
#time private theorem cell16_65 : integerBlock pieces 16 2080 32 = true := by decide +kernel
#time private theorem cell16_66 : integerBlock pieces 16 2112 32 = true := by decide +kernel
#time private theorem cell16_67 : integerBlock pieces 16 2144 32 = true := by decide +kernel
#time private theorem cell16_68 : integerBlock pieces 16 2176 32 = true := by decide +kernel
#time private theorem cell16_69 : integerBlock pieces 16 2208 32 = true := by decide +kernel
#time private theorem cell16_70 : integerBlock pieces 16 2240 32 = true := by decide +kernel
#time private theorem cell16_71 : integerBlock pieces 16 2272 32 = true := by decide +kernel

private theorem blocks16 : ∀ b : Fin 72, integerBlock pieces 16 (32*b.val) 32 = true
  | ⟨0,_⟩ => cell16_0
  | ⟨1,_⟩ => cell16_1
  | ⟨2,_⟩ => cell16_2
  | ⟨3,_⟩ => cell16_3
  | ⟨4,_⟩ => cell16_4
  | ⟨5,_⟩ => cell16_5
  | ⟨6,_⟩ => cell16_6
  | ⟨7,_⟩ => cell16_7
  | ⟨8,_⟩ => cell16_8
  | ⟨9,_⟩ => cell16_9
  | ⟨10,_⟩ => cell16_10
  | ⟨11,_⟩ => cell16_11
  | ⟨12,_⟩ => cell16_12
  | ⟨13,_⟩ => cell16_13
  | ⟨14,_⟩ => cell16_14
  | ⟨15,_⟩ => cell16_15
  | ⟨16,_⟩ => cell16_16
  | ⟨17,_⟩ => cell16_17
  | ⟨18,_⟩ => cell16_18
  | ⟨19,_⟩ => cell16_19
  | ⟨20,_⟩ => cell16_20
  | ⟨21,_⟩ => cell16_21
  | ⟨22,_⟩ => cell16_22
  | ⟨23,_⟩ => cell16_23
  | ⟨24,_⟩ => cell16_24
  | ⟨25,_⟩ => cell16_25
  | ⟨26,_⟩ => cell16_26
  | ⟨27,_⟩ => cell16_27
  | ⟨28,_⟩ => cell16_28
  | ⟨29,_⟩ => cell16_29
  | ⟨30,_⟩ => cell16_30
  | ⟨31,_⟩ => cell16_31
  | ⟨32,_⟩ => cell16_32
  | ⟨33,_⟩ => cell16_33
  | ⟨34,_⟩ => cell16_34
  | ⟨35,_⟩ => cell16_35
  | ⟨36,_⟩ => cell16_36
  | ⟨37,_⟩ => cell16_37
  | ⟨38,_⟩ => cell16_38
  | ⟨39,_⟩ => cell16_39
  | ⟨40,_⟩ => cell16_40
  | ⟨41,_⟩ => cell16_41
  | ⟨42,_⟩ => cell16_42
  | ⟨43,_⟩ => cell16_43
  | ⟨44,_⟩ => cell16_44
  | ⟨45,_⟩ => cell16_45
  | ⟨46,_⟩ => cell16_46
  | ⟨47,_⟩ => cell16_47
  | ⟨48,_⟩ => cell16_48
  | ⟨49,_⟩ => cell16_49
  | ⟨50,_⟩ => cell16_50
  | ⟨51,_⟩ => cell16_51
  | ⟨52,_⟩ => cell16_52
  | ⟨53,_⟩ => cell16_53
  | ⟨54,_⟩ => cell16_54
  | ⟨55,_⟩ => cell16_55
  | ⟨56,_⟩ => cell16_56
  | ⟨57,_⟩ => cell16_57
  | ⟨58,_⟩ => cell16_58
  | ⟨59,_⟩ => cell16_59
  | ⟨60,_⟩ => cell16_60
  | ⟨61,_⟩ => cell16_61
  | ⟨62,_⟩ => cell16_62
  | ⟨63,_⟩ => cell16_63
  | ⟨64,_⟩ => cell16_64
  | ⟨65,_⟩ => cell16_65
  | ⟨66,_⟩ => cell16_66
  | ⟨67,_⟩ => cell16_67
  | ⟨68,_⟩ => cell16_68
  | ⟨69,_⟩ => cell16_69
  | ⟨70,_⟩ => cell16_70
  | ⟨71,_⟩ => cell16_71
  | ⟨b+72,h⟩ => by omega

theorem valid16 (j : Fin (18*coarse)) : CellOK pieces 16 j := by
  have hj : j.val < 2304 := j.isLt
  have hb := blocks16 ⟨j.val/32,by omega⟩
  have h := integerBlock_sound pieces 16 (32*(j.val/32)) 32 hb (j.val%32) (by omega)
  simpa only [Nat.div_add_mod] using h

end LegendreP2.Proofs.H27a.Price
