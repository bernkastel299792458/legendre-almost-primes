import MaskLegacyTotientCheckedPart00

import MaskLegacyTotientCheckedPart01

import MaskLegacyTotientCheckedPart02

import MaskLegacyTotientCheckedPart03

import MaskLegacyTotientCheckedPart04

import MaskLegacyTotientCheckedPart05

import MaskLegacyTotientCheckedPart06

import MaskLegacyTotientCheckedPart07

import MaskLegacyTotientCheckedPart08

import MaskLegacyTotientCheckedPart09

import MaskLegacyTotientCheckedPart10

import MaskLegacyTotientCheckedPart11

import MaskLegacyTotientCheckedPart12

import MaskLegacyTotientCheckedPart13

import MaskLegacyTotientCheckedPart14

import MaskLegacyTotientCheckedPart15

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem totientTable_checked (n : ℕ) (hn : n < 4096) : totientRowOK totientTable totientUnit n := by
  by_cases small0 : n < 64
  · have h := totientSlice0 (n-0) (by omega)
    simpa only [show 0+(n-0)=n by omega] using h
  by_cases small1 : n < 128
  · have h := totientSlice64 (n-64) (by omega)
    simpa only [show 64+(n-64)=n by omega] using h
  clear small0
  by_cases small2 : n < 192
  · have h := totientSlice128 (n-128) (by omega)
    simpa only [show 128+(n-128)=n by omega] using h
  clear small1
  by_cases small3 : n < 256
  · have h := totientSlice192 (n-192) (by omega)
    simpa only [show 192+(n-192)=n by omega] using h
  clear small2
  by_cases small4 : n < 320
  · have h := totientSlice256 (n-256) (by omega)
    simpa only [show 256+(n-256)=n by omega] using h
  clear small3
  by_cases small5 : n < 384
  · have h := totientSlice320 (n-320) (by omega)
    simpa only [show 320+(n-320)=n by omega] using h
  clear small4
  by_cases small6 : n < 448
  · have h := totientSlice384 (n-384) (by omega)
    simpa only [show 384+(n-384)=n by omega] using h
  clear small5
  by_cases small7 : n < 512
  · have h := totientSlice448 (n-448) (by omega)
    simpa only [show 448+(n-448)=n by omega] using h
  clear small6
  by_cases small8 : n < 576
  · have h := totientSlice512 (n-512) (by omega)
    simpa only [show 512+(n-512)=n by omega] using h
  clear small7
  by_cases small9 : n < 640
  · have h := totientSlice576 (n-576) (by omega)
    simpa only [show 576+(n-576)=n by omega] using h
  clear small8
  by_cases small10 : n < 704
  · have h := totientSlice640 (n-640) (by omega)
    simpa only [show 640+(n-640)=n by omega] using h
  clear small9
  by_cases small11 : n < 768
  · have h := totientSlice704 (n-704) (by omega)
    simpa only [show 704+(n-704)=n by omega] using h
  clear small10
  by_cases small12 : n < 832
  · have h := totientSlice768 (n-768) (by omega)
    simpa only [show 768+(n-768)=n by omega] using h
  clear small11
  by_cases small13 : n < 896
  · have h := totientSlice832 (n-832) (by omega)
    simpa only [show 832+(n-832)=n by omega] using h
  clear small12
  by_cases small14 : n < 960
  · have h := totientSlice896 (n-896) (by omega)
    simpa only [show 896+(n-896)=n by omega] using h
  clear small13
  by_cases small15 : n < 1024
  · have h := totientSlice960 (n-960) (by omega)
    simpa only [show 960+(n-960)=n by omega] using h
  clear small14
  by_cases small16 : n < 1088
  · have h := totientSlice1024 (n-1024) (by omega)
    simpa only [show 1024+(n-1024)=n by omega] using h
  clear small15
  by_cases small17 : n < 1152
  · have h := totientSlice1088 (n-1088) (by omega)
    simpa only [show 1088+(n-1088)=n by omega] using h
  clear small16
  by_cases small18 : n < 1216
  · have h := totientSlice1152 (n-1152) (by omega)
    simpa only [show 1152+(n-1152)=n by omega] using h
  clear small17
  by_cases small19 : n < 1280
  · have h := totientSlice1216 (n-1216) (by omega)
    simpa only [show 1216+(n-1216)=n by omega] using h
  clear small18
  by_cases small20 : n < 1344
  · have h := totientSlice1280 (n-1280) (by omega)
    simpa only [show 1280+(n-1280)=n by omega] using h
  clear small19
  by_cases small21 : n < 1408
  · have h := totientSlice1344 (n-1344) (by omega)
    simpa only [show 1344+(n-1344)=n by omega] using h
  clear small20
  by_cases small22 : n < 1472
  · have h := totientSlice1408 (n-1408) (by omega)
    simpa only [show 1408+(n-1408)=n by omega] using h
  clear small21
  by_cases small23 : n < 1536
  · have h := totientSlice1472 (n-1472) (by omega)
    simpa only [show 1472+(n-1472)=n by omega] using h
  clear small22
  by_cases small24 : n < 1600
  · have h := totientSlice1536 (n-1536) (by omega)
    simpa only [show 1536+(n-1536)=n by omega] using h
  clear small23
  by_cases small25 : n < 1664
  · have h := totientSlice1600 (n-1600) (by omega)
    simpa only [show 1600+(n-1600)=n by omega] using h
  clear small24
  by_cases small26 : n < 1728
  · have h := totientSlice1664 (n-1664) (by omega)
    simpa only [show 1664+(n-1664)=n by omega] using h
  clear small25
  by_cases small27 : n < 1792
  · have h := totientSlice1728 (n-1728) (by omega)
    simpa only [show 1728+(n-1728)=n by omega] using h
  clear small26
  by_cases small28 : n < 1856
  · have h := totientSlice1792 (n-1792) (by omega)
    simpa only [show 1792+(n-1792)=n by omega] using h
  clear small27
  by_cases small29 : n < 1920
  · have h := totientSlice1856 (n-1856) (by omega)
    simpa only [show 1856+(n-1856)=n by omega] using h
  clear small28
  by_cases small30 : n < 1984
  · have h := totientSlice1920 (n-1920) (by omega)
    simpa only [show 1920+(n-1920)=n by omega] using h
  clear small29
  by_cases small31 : n < 2048
  · have h := totientSlice1984 (n-1984) (by omega)
    simpa only [show 1984+(n-1984)=n by omega] using h
  clear small30
  by_cases small32 : n < 2112
  · have h := totientSlice2048 (n-2048) (by omega)
    simpa only [show 2048+(n-2048)=n by omega] using h
  clear small31
  by_cases small33 : n < 2176
  · have h := totientSlice2112 (n-2112) (by omega)
    simpa only [show 2112+(n-2112)=n by omega] using h
  clear small32
  by_cases small34 : n < 2240
  · have h := totientSlice2176 (n-2176) (by omega)
    simpa only [show 2176+(n-2176)=n by omega] using h
  clear small33
  by_cases small35 : n < 2304
  · have h := totientSlice2240 (n-2240) (by omega)
    simpa only [show 2240+(n-2240)=n by omega] using h
  clear small34
  by_cases small36 : n < 2368
  · have h := totientSlice2304 (n-2304) (by omega)
    simpa only [show 2304+(n-2304)=n by omega] using h
  clear small35
  by_cases small37 : n < 2432
  · have h := totientSlice2368 (n-2368) (by omega)
    simpa only [show 2368+(n-2368)=n by omega] using h
  clear small36
  by_cases small38 : n < 2496
  · have h := totientSlice2432 (n-2432) (by omega)
    simpa only [show 2432+(n-2432)=n by omega] using h
  clear small37
  by_cases small39 : n < 2560
  · have h := totientSlice2496 (n-2496) (by omega)
    simpa only [show 2496+(n-2496)=n by omega] using h
  clear small38
  by_cases small40 : n < 2624
  · have h := totientSlice2560 (n-2560) (by omega)
    simpa only [show 2560+(n-2560)=n by omega] using h
  clear small39
  by_cases small41 : n < 2688
  · have h := totientSlice2624 (n-2624) (by omega)
    simpa only [show 2624+(n-2624)=n by omega] using h
  clear small40
  by_cases small42 : n < 2752
  · have h := totientSlice2688 (n-2688) (by omega)
    simpa only [show 2688+(n-2688)=n by omega] using h
  clear small41
  by_cases small43 : n < 2816
  · have h := totientSlice2752 (n-2752) (by omega)
    simpa only [show 2752+(n-2752)=n by omega] using h
  clear small42
  by_cases small44 : n < 2880
  · have h := totientSlice2816 (n-2816) (by omega)
    simpa only [show 2816+(n-2816)=n by omega] using h
  clear small43
  by_cases small45 : n < 2944
  · have h := totientSlice2880 (n-2880) (by omega)
    simpa only [show 2880+(n-2880)=n by omega] using h
  clear small44
  by_cases small46 : n < 3008
  · have h := totientSlice2944 (n-2944) (by omega)
    simpa only [show 2944+(n-2944)=n by omega] using h
  clear small45
  by_cases small47 : n < 3072
  · have h := totientSlice3008 (n-3008) (by omega)
    simpa only [show 3008+(n-3008)=n by omega] using h
  clear small46
  by_cases small48 : n < 3136
  · have h := totientSlice3072 (n-3072) (by omega)
    simpa only [show 3072+(n-3072)=n by omega] using h
  clear small47
  by_cases small49 : n < 3200
  · have h := totientSlice3136 (n-3136) (by omega)
    simpa only [show 3136+(n-3136)=n by omega] using h
  clear small48
  by_cases small50 : n < 3264
  · have h := totientSlice3200 (n-3200) (by omega)
    simpa only [show 3200+(n-3200)=n by omega] using h
  clear small49
  by_cases small51 : n < 3328
  · have h := totientSlice3264 (n-3264) (by omega)
    simpa only [show 3264+(n-3264)=n by omega] using h
  clear small50
  by_cases small52 : n < 3392
  · have h := totientSlice3328 (n-3328) (by omega)
    simpa only [show 3328+(n-3328)=n by omega] using h
  clear small51
  by_cases small53 : n < 3456
  · have h := totientSlice3392 (n-3392) (by omega)
    simpa only [show 3392+(n-3392)=n by omega] using h
  clear small52
  by_cases small54 : n < 3520
  · have h := totientSlice3456 (n-3456) (by omega)
    simpa only [show 3456+(n-3456)=n by omega] using h
  clear small53
  by_cases small55 : n < 3584
  · have h := totientSlice3520 (n-3520) (by omega)
    simpa only [show 3520+(n-3520)=n by omega] using h
  clear small54
  by_cases small56 : n < 3648
  · have h := totientSlice3584 (n-3584) (by omega)
    simpa only [show 3584+(n-3584)=n by omega] using h
  clear small55
  by_cases small57 : n < 3712
  · have h := totientSlice3648 (n-3648) (by omega)
    simpa only [show 3648+(n-3648)=n by omega] using h
  clear small56
  by_cases small58 : n < 3776
  · have h := totientSlice3712 (n-3712) (by omega)
    simpa only [show 3712+(n-3712)=n by omega] using h
  clear small57
  by_cases small59 : n < 3840
  · have h := totientSlice3776 (n-3776) (by omega)
    simpa only [show 3776+(n-3776)=n by omega] using h
  clear small58
  by_cases small60 : n < 3904
  · have h := totientSlice3840 (n-3840) (by omega)
    simpa only [show 3840+(n-3840)=n by omega] using h
  clear small59
  by_cases small61 : n < 3968
  · have h := totientSlice3904 (n-3904) (by omega)
    simpa only [show 3904+(n-3904)=n by omega] using h
  clear small60
  by_cases small62 : n < 4032
  · have h := totientSlice3968 (n-3968) (by omega)
    simpa only [show 3968+(n-3968)=n by omega] using h
  clear small61
  have h := totientSlice4032 (n-4032) (by omega)
  simpa only [show 4032+(n-4032)=n by omega] using h
#print axioms totientTable_checked
end LegendreP2.Proofs.H28
