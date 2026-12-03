import LegendreP2.Proofs.H28.WheelPeriod30030_00

/-! U2t, S7 §I. Scaled wheel-prefix errors from 16384 to 30030. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Proofs.G28

set_option maxHeartbeats 0
set_option maxRecDepth 4096

private theorem bound30030_16512 : SliceBound 30030 5760 (-100770) 106530 0 16512 (25920) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 16384 128 (12450) (25920)
    bound30030_16384 (by decide +kernel)

private theorem bound30030_16640 : SliceBound 30030 5760 (-100770) 106530 0 16640 (9360) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 16512 128 (25920) (9360)
    bound30030_16512 (by decide +kernel)

private theorem bound30030_16768 : SliceBound 30030 5760 (-100770) 106530 0 16768 (-37230) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 16640 128 (9360) (-37230)
    bound30030_16640 (by decide +kernel)

private theorem bound30030_16896 : SliceBound 30030 5760 (-100770) 106530 0 16896 (-23760) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 16768 128 (-37230) (-23760)
    bound30030_16768 (by decide +kernel)

private theorem bound30030_17024 : SliceBound 30030 5760 (-100770) 106530 0 17024 (-40320) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 16896 128 (-23760) (-40320)
    bound30030_16896 (by decide +kernel)

private theorem bound30030_17152 : SliceBound 30030 5760 (-100770) 106530 0 17152 (-56880) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 17024 128 (-40320) (-56880)
    bound30030_17024 (by decide +kernel)

private theorem bound30030_17280 : SliceBound 30030 5760 (-100770) 106530 0 17280 (16650) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 17152 128 (-56880) (16650)
    bound30030_17152 (by decide +kernel)

private theorem bound30030_17408 : SliceBound 30030 5760 (-100770) 106530 0 17408 (-29940) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 17280 128 (16650) (-29940)
    bound30030_17280 (by decide +kernel)

private theorem bound30030_17536 : SliceBound 30030 5760 (-100770) 106530 0 17536 (13560) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 17408 128 (-29940) (13560)
    bound30030_17408 (by decide +kernel)

private theorem bound30030_17664 : SliceBound 30030 5760 (-100770) 106530 0 17664 (57060) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 17536 128 (13560) (57060)
    bound30030_17536 (by decide +kernel)

private theorem bound30030_17792 : SliceBound 30030 5760 (-100770) 106530 0 17792 (10470) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 17664 128 (57060) (10470)
    bound30030_17664 (by decide +kernel)

private theorem bound30030_17920 : SliceBound 30030 5760 (-100770) 106530 0 17920 (-6090) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 17792 128 (10470) (-6090)
    bound30030_17792 (by decide +kernel)

private theorem bound30030_18048 : SliceBound 30030 5760 (-100770) 106530 0 18048 (7380) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 17920 128 (-6090) (7380)
    bound30030_17920 (by decide +kernel)

private theorem bound30030_18176 : SliceBound 30030 5760 (-100770) 106530 0 18176 (20850) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 18048 128 (7380) (20850)
    bound30030_18048 (by decide +kernel)

private theorem bound30030_18304 : SliceBound 30030 5760 (-100770) 106530 0 18304 (4290) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 18176 128 (20850) (4290)
    bound30030_18176 (by decide +kernel)

private theorem bound30030_18432 : SliceBound 30030 5760 (-100770) 106530 0 18432 (-42300) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 18304 128 (4290) (-42300)
    bound30030_18304 (by decide +kernel)

private theorem bound30030_18560 : SliceBound 30030 5760 (-100770) 106530 0 18560 (31230) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 18432 128 (-42300) (31230)
    bound30030_18432 (by decide +kernel)

private theorem bound30030_18688 : SliceBound 30030 5760 (-100770) 106530 0 18688 (-15360) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 18560 128 (31230) (-15360)
    bound30030_18560 (by decide +kernel)

private theorem bound30030_18816 : SliceBound 30030 5760 (-100770) 106530 0 18816 (-31920) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 18688 128 (-15360) (-31920)
    bound30030_18688 (by decide +kernel)

private theorem bound30030_18944 : SliceBound 30030 5760 (-100770) 106530 0 18944 (-18450) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 18816 128 (-31920) (-18450)
    bound30030_18816 (by decide +kernel)

private theorem bound30030_19072 : SliceBound 30030 5760 (-100770) 106530 0 19072 (-35010) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 18944 128 (-18450) (-35010)
    bound30030_18944 (by decide +kernel)

private theorem bound30030_19200 : SliceBound 30030 5760 (-100770) 106530 0 19200 (8490) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 19072 128 (-35010) (8490)
    bound30030_19072 (by decide +kernel)

private theorem bound30030_19328 : SliceBound 30030 5760 (-100770) 106530 0 19328 (-38100) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 19200 128 (8490) (-38100)
    bound30030_19200 (by decide +kernel)

private theorem bound30030_19456 : SliceBound 30030 5760 (-100770) 106530 0 19456 (-54660) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 19328 128 (-38100) (-54660)
    bound30030_19328 (by decide +kernel)

private theorem bound30030_19584 : SliceBound 30030 5760 (-100770) 106530 0 19584 (18870) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 19456 128 (-54660) (18870)
    bound30030_19456 (by decide +kernel)

private theorem bound30030_19712 : SliceBound 30030 5760 (-100770) 106530 0 19712 (-27720) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 19584 128 (18870) (-27720)
    bound30030_19584 (by decide +kernel)

private theorem bound30030_19840 : SliceBound 30030 5760 (-100770) 106530 0 19840 (-44280) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 19712 128 (-27720) (-44280)
    bound30030_19712 (by decide +kernel)

private theorem bound30030_19968 : SliceBound 30030 5760 (-100770) 106530 0 19968 (29250) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 19840 128 (-44280) (29250)
    bound30030_19840 (by decide +kernel)

private theorem bound30030_20096 : SliceBound 30030 5760 (-100770) 106530 0 20096 (-17340) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 19968 128 (29250) (-17340)
    bound30030_19968 (by decide +kernel)

private theorem bound30030_20224 : SliceBound 30030 5760 (-100770) 106530 0 20224 (-3870) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 20096 128 (-17340) (-3870)
    bound30030_20096 (by decide +kernel)

private theorem bound30030_20352 : SliceBound 30030 5760 (-100770) 106530 0 20352 (9600) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 20224 128 (-3870) (9600)
    bound30030_20224 (by decide +kernel)

private theorem bound30030_20480 : SliceBound 30030 5760 (-100770) 106530 0 20480 (23070) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 20352 128 (9600) (23070)
    bound30030_20352 (by decide +kernel)

private theorem bound30030_20608 : SliceBound 30030 5760 (-100770) 106530 0 20608 (-53550) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 20480 128 (23070) (-53550)
    bound30030_20480 (by decide +kernel)

private theorem bound30030_20736 : SliceBound 30030 5760 (-100770) 106530 0 20736 (-10050) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 20608 128 (-53550) (-10050)
    bound30030_20608 (by decide +kernel)

private theorem bound30030_20864 : SliceBound 30030 5760 (-100770) 106530 0 20864 (63480) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 20736 128 (-10050) (63480)
    bound30030_20736 (by decide +kernel)

private theorem bound30030_20992 : SliceBound 30030 5760 (-100770) 106530 0 20992 (16890) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 20864 128 (63480) (16890)
    bound30030_20864 (by decide +kernel)

private theorem bound30030_21120 : SliceBound 30030 5760 (-100770) 106530 0 21120 (-29700) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 20992 128 (16890) (-29700)
    bound30030_20992 (by decide +kernel)

private theorem bound30030_21248 : SliceBound 30030 5760 (-100770) 106530 0 21248 (-16230) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 21120 128 (-29700) (-16230)
    bound30030_21120 (by decide +kernel)

private theorem bound30030_21376 : SliceBound 30030 5760 (-100770) 106530 0 21376 (-62820) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 21248 128 (-16230) (-62820)
    bound30030_21248 (by decide +kernel)

private theorem bound30030_21504 : SliceBound 30030 5760 (-100770) 106530 0 21504 (10710) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 21376 128 (-62820) (10710)
    bound30030_21376 (by decide +kernel)

private theorem bound30030_21632 : SliceBound 30030 5760 (-100770) 106530 0 21632 (-5850) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 21504 128 (10710) (-5850)
    bound30030_21504 (by decide +kernel)

private theorem bound30030_21760 : SliceBound 30030 5760 (-100770) 106530 0 21760 (-22410) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 21632 128 (-5850) (-22410)
    bound30030_21632 (by decide +kernel)

private theorem bound30030_21888 : SliceBound 30030 5760 (-100770) 106530 0 21888 (51120) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 21760 128 (-22410) (51120)
    bound30030_21760 (by decide +kernel)

private theorem bound30030_22016 : SliceBound 30030 5760 (-100770) 106530 0 22016 (-25500) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 21888 128 (51120) (-25500)
    bound30030_21888 (by decide +kernel)

private theorem bound30030_22144 : SliceBound 30030 5760 (-100770) 106530 0 22144 (-42060) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 22016 128 (-25500) (-42060)
    bound30030_22016 (by decide +kernel)

private theorem bound30030_22272 : SliceBound 30030 5760 (-100770) 106530 0 22272 (-28590) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 22144 128 (-42060) (-28590)
    bound30030_22144 (by decide +kernel)

private theorem bound30030_22400 : SliceBound 30030 5760 (-100770) 106530 0 22400 (-45150) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 22272 128 (-28590) (-45150)
    bound30030_22272 (by decide +kernel)

private theorem bound30030_22528 : SliceBound 30030 5760 (-100770) 106530 0 22528 (-1650) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 22400 128 (-45150) (-1650)
    bound30030_22400 (by decide +kernel)

private theorem bound30030_22656 : SliceBound 30030 5760 (-100770) 106530 0 22656 (-48240) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 22528 128 (-1650) (-48240)
    bound30030_22528 (by decide +kernel)

private theorem bound30030_22784 : SliceBound 30030 5760 (-100770) 106530 0 22784 (-34770) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 22656 128 (-48240) (-34770)
    bound30030_22656 (by decide +kernel)

private theorem bound30030_22912 : SliceBound 30030 5760 (-100770) 106530 0 22912 (-21300) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 22784 128 (-34770) (-21300)
    bound30030_22784 (by decide +kernel)

private theorem bound30030_23040 : SliceBound 30030 5760 (-100770) 106530 0 23040 (-37860) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 22912 128 (-21300) (-37860)
    bound30030_22912 (by decide +kernel)

private theorem bound30030_23168 : SliceBound 30030 5760 (-100770) 106530 0 23168 (5640) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 23040 128 (-37860) (5640)
    bound30030_23040 (by decide +kernel)

private theorem bound30030_23296 : SliceBound 30030 5760 (-100770) 106530 0 23296 (-40950) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 23168 128 (5640) (-40950)
    bound30030_23168 (by decide +kernel)

private theorem bound30030_23424 : SliceBound 30030 5760 (-100770) 106530 0 23424 (2550) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 23296 128 (-40950) (2550)
    bound30030_23296 (by decide +kernel)

private theorem bound30030_23552 : SliceBound 30030 5760 (-100770) 106530 0 23552 (-14010) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 23424 128 (2550) (-14010)
    bound30030_23424 (by decide +kernel)

private theorem bound30030_23680 : SliceBound 30030 5760 (-100770) 106530 0 23680 (-30570) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 23552 128 (-14010) (-30570)
    bound30030_23552 (by decide +kernel)

private theorem bound30030_23808 : SliceBound 30030 5760 (-100770) 106530 0 23808 (-47130) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 23680 128 (-30570) (-47130)
    bound30030_23680 (by decide +kernel)

private theorem bound30030_23936 : SliceBound 30030 5760 (-100770) 106530 0 23936 (-3630) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 23808 128 (-47130) (-3630)
    bound30030_23808 (by decide +kernel)

private theorem bound30030_24064 : SliceBound 30030 5760 (-100770) 106530 0 24064 (-20190) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 23936 128 (-3630) (-20190)
    bound30030_23936 (by decide +kernel)

private theorem bound30030_24192 : SliceBound 30030 5760 (-100770) 106530 0 24192 (53340) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 24064 128 (-20190) (53340)
    bound30030_24064 (by decide +kernel)

private theorem bound30030_24320 : SliceBound 30030 5760 (-100770) 106530 0 24320 (6750) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 24192 128 (53340) (6750)
    bound30030_24192 (by decide +kernel)

private theorem bound30030_24448 : SliceBound 30030 5760 (-100770) 106530 0 24448 (-39840) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 24320 128 (6750) (-39840)
    bound30030_24320 (by decide +kernel)

private theorem bound30030_24576 : SliceBound 30030 5760 (-100770) 106530 0 24576 (3660) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 24448 128 (-39840) (3660)
    bound30030_24448 (by decide +kernel)

private theorem bound30030_24704 : SliceBound 30030 5760 (-100770) 106530 0 24704 (17130) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 24576 128 (3660) (17130)
    bound30030_24576 (by decide +kernel)

private theorem bound30030_24832 : SliceBound 30030 5760 (-100770) 106530 0 24832 (570) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 24704 128 (17130) (570)
    bound30030_24704 (by decide +kernel)

private theorem bound30030_24960 : SliceBound 30030 5760 (-100770) 106530 0 24960 (-15990) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 24832 128 (570) (-15990)
    bound30030_24832 (by decide +kernel)

private theorem bound30030_25088 : SliceBound 30030 5760 (-100770) 106530 0 25088 (-2520) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 24960 128 (-15990) (-2520)
    bound30030_24960 (by decide +kernel)

private theorem bound30030_25216 : SliceBound 30030 5760 (-100770) 106530 0 25216 (-49110) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 25088 128 (-2520) (-49110)
    bound30030_25088 (by decide +kernel)

private theorem bound30030_25344 : SliceBound 30030 5760 (-100770) 106530 0 25344 (-35640) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 25216 128 (-49110) (-35640)
    bound30030_25216 (by decide +kernel)

private theorem bound30030_25472 : SliceBound 30030 5760 (-100770) 106530 0 25472 (7860) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 25344 128 (-35640) (7860)
    bound30030_25344 (by decide +kernel)

private theorem bound30030_25600 : SliceBound 30030 5760 (-100770) 106530 0 25600 (-38730) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 25472 128 (7860) (-38730)
    bound30030_25472 (by decide +kernel)

private theorem bound30030_25728 : SliceBound 30030 5760 (-100770) 106530 0 25728 (4770) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 25600 128 (-38730) (4770)
    bound30030_25600 (by decide +kernel)

private theorem bound30030_25856 : SliceBound 30030 5760 (-100770) 106530 0 25856 (18240) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 25728 128 (4770) (18240)
    bound30030_25728 (by decide +kernel)

private theorem bound30030_25984 : SliceBound 30030 5760 (-100770) 106530 0 25984 (1680) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 25856 128 (18240) (1680)
    bound30030_25856 (by decide +kernel)

private theorem bound30030_26112 : SliceBound 30030 5760 (-100770) 106530 0 26112 (15150) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 25984 128 (1680) (15150)
    bound30030_25984 (by decide +kernel)

private theorem bound30030_26240 : SliceBound 30030 5760 (-100770) 106530 0 26240 (28620) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 26112 128 (15150) (28620)
    bound30030_26112 (by decide +kernel)

private theorem bound30030_26368 : SliceBound 30030 5760 (-100770) 106530 0 26368 (12060) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 26240 128 (28620) (12060)
    bound30030_26240 (by decide +kernel)

private theorem bound30030_26496 : SliceBound 30030 5760 (-100770) 106530 0 26496 (25530) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 26368 128 (12060) (25530)
    bound30030_26368 (by decide +kernel)

private theorem bound30030_26624 : SliceBound 30030 5760 (-100770) 106530 0 26624 (-51090) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 26496 128 (25530) (-51090)
    bound30030_26496 (by decide +kernel)

private theorem bound30030_26752 : SliceBound 30030 5760 (-100770) 106530 0 26752 (22440) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 26624 128 (-51090) (22440)
    bound30030_26624 (by decide +kernel)

private theorem bound30030_26880 : SliceBound 30030 5760 (-100770) 106530 0 26880 (35910) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 26752 128 (22440) (35910)
    bound30030_26752 (by decide +kernel)

private theorem bound30030_27008 : SliceBound 30030 5760 (-100770) 106530 0 27008 (-10680) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 26880 128 (35910) (-10680)
    bound30030_26880 (by decide +kernel)

private theorem bound30030_27136 : SliceBound 30030 5760 (-100770) 106530 0 27136 (2790) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 27008 128 (-10680) (2790)
    bound30030_27008 (by decide +kernel)

private theorem bound30030_27264 : SliceBound 30030 5760 (-100770) 106530 0 27264 (16260) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 27136 128 (2790) (16260)
    bound30030_27136 (by decide +kernel)

private theorem bound30030_27392 : SliceBound 30030 5760 (-100770) 106530 0 27392 (29730) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 27264 128 (16260) (29730)
    bound30030_27264 (by decide +kernel)

private theorem bound30030_27520 : SliceBound 30030 5760 (-100770) 106530 0 27520 (-16860) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 27392 128 (29730) (-16860)
    bound30030_27392 (by decide +kernel)

private theorem bound30030_27648 : SliceBound 30030 5760 (-100770) 106530 0 27648 (-3390) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 27520 128 (-16860) (-3390)
    bound30030_27520 (by decide +kernel)

private theorem bound30030_27776 : SliceBound 30030 5760 (-100770) 106530 0 27776 (40110) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 27648 128 (-3390) (40110)
    bound30030_27648 (by decide +kernel)

private theorem bound30030_27904 : SliceBound 30030 5760 (-100770) 106530 0 27904 (23550) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 27776 128 (40110) (23550)
    bound30030_27776 (by decide +kernel)

private theorem bound30030_28032 : SliceBound 30030 5760 (-100770) 106530 0 28032 (6990) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 27904 128 (23550) (6990)
    bound30030_27904 (by decide +kernel)

private theorem bound30030_28160 : SliceBound 30030 5760 (-100770) 106530 0 28160 (20460) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 28032 128 (6990) (20460)
    bound30030_28032 (by decide +kernel)

private theorem bound30030_28288 : SliceBound 30030 5760 (-100770) 106530 0 28288 (-26130) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 28160 128 (20460) (-26130)
    bound30030_28160 (by decide +kernel)

private theorem bound30030_28416 : SliceBound 30030 5760 (-100770) 106530 0 28416 (-12660) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 28288 128 (-26130) (-12660)
    bound30030_28288 (by decide +kernel)

private theorem bound30030_28544 : SliceBound 30030 5760 (-100770) 106530 0 28544 (60870) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 28416 128 (-12660) (60870)
    bound30030_28416 (by decide +kernel)

private theorem bound30030_28672 : SliceBound 30030 5760 (-100770) 106530 0 28672 (44310) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 28544 128 (60870) (44310)
    bound30030_28544 (by decide +kernel)

private theorem bound30030_28800 : SliceBound 30030 5760 (-100770) 106530 0 28800 (27750) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 28672 128 (44310) (27750)
    bound30030_28672 (by decide +kernel)

private theorem bound30030_28928 : SliceBound 30030 5760 (-100770) 106530 0 28928 (11190) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 28800 128 (27750) (11190)
    bound30030_28800 (by decide +kernel)

private theorem bound30030_29056 : SliceBound 30030 5760 (-100770) 106530 0 29056 (54690) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 28928 128 (11190) (54690)
    bound30030_28928 (by decide +kernel)

private theorem bound30030_29184 : SliceBound 30030 5760 (-100770) 106530 0 29184 (38130) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 29056 128 (54690) (38130)
    bound30030_29056 (by decide +kernel)

private theorem bound30030_29312 : SliceBound 30030 5760 (-100770) 106530 0 29312 (21570) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 29184 128 (38130) (21570)
    bound30030_29184 (by decide +kernel)

private theorem bound30030_29440 : SliceBound 30030 5760 (-100770) 106530 0 29440 (35040) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 29312 128 (21570) (35040)
    bound30030_29312 (by decide +kernel)

private theorem bound30030_29568 : SliceBound 30030 5760 (-100770) 106530 0 29568 (-11550) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 29440 128 (35040) (-11550)
    bound30030_29440 (by decide +kernel)

private theorem bound30030_29696 : SliceBound 30030 5760 (-100770) 106530 0 29696 (1920) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 29568 128 (-11550) (1920)
    bound30030_29568 (by decide +kernel)

private theorem bound30030_29824 : SliceBound 30030 5760 (-100770) 106530 0 29824 (-44670) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 29696 128 (1920) (-44670)
    bound30030_29696 (by decide +kernel)

private theorem bound30030_29952 : SliceBound 30030 5760 (-100770) 106530 0 29952 (-31200) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 29824 128 (-44670) (-31200)
    bound30030_29824 (by decide +kernel)

theorem bound30030_30030 : SliceBound 30030 5760 (-100770) 106530 0 30030 (0) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 29952 78 (-31200) (0)
    bound30030_29952 (by decide +kernel)

theorem wheelPrefix30030 : WheelPrefixBounds 30030 5760 (-100770) 106530 :=
  wheelPrefix_sound 30030 5760 (-100770) 106530 (by decide) bound30030_30030

#print axioms wheelPrefix30030

end LegendreP2.Proofs.H28
