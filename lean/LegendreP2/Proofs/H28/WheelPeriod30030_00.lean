import LegendreP2.Proofs.H28.WheelPrefix

/-! U2t, S7 §I. Scaled wheel-prefix errors from 0 to 16384. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Proofs.G28

set_option maxHeartbeats 0
set_option maxRecDepth 4096

private theorem bound30030_128 : SliceBound 30030 5760 (-100770) 106530 0 128 (43500) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 0 128 (0) (43500)
    (wheelSlice_zero 30030 5760 (-100770) 106530 (by decide) (by decide)) (by decide +kernel)

private theorem bound30030_256 : SliceBound 30030 5760 (-100770) 106530 0 256 (-3090) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 128 128 (43500) (-3090)
    bound30030_128 (by decide +kernel)

private theorem bound30030_384 : SliceBound 30030 5760 (-100770) 106530 0 384 (10380) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 256 128 (-3090) (10380)
    bound30030_256 (by decide +kernel)

private theorem bound30030_512 : SliceBound 30030 5760 (-100770) 106530 0 512 (-6180) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 384 128 (10380) (-6180)
    bound30030_384 (by decide +kernel)

private theorem bound30030_640 : SliceBound 30030 5760 (-100770) 106530 0 640 (-52770) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 512 128 (-6180) (-52770)
    bound30030_512 (by decide +kernel)

private theorem bound30030_768 : SliceBound 30030 5760 (-100770) 106530 0 768 (-39300) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 640 128 (-52770) (-39300)
    bound30030_640 (by decide +kernel)

private theorem bound30030_896 : SliceBound 30030 5760 (-100770) 106530 0 896 (-25830) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 768 128 (-39300) (-25830)
    bound30030_768 (by decide +kernel)

private theorem bound30030_1024 : SliceBound 30030 5760 (-100770) 106530 0 1024 (-12360) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 896 128 (-25830) (-12360)
    bound30030_896 (by decide +kernel)

private theorem bound30030_1152 : SliceBound 30030 5760 (-100770) 106530 0 1152 (-28920) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 1024 128 (-12360) (-28920)
    bound30030_1024 (by decide +kernel)

private theorem bound30030_1280 : SliceBound 30030 5760 (-100770) 106530 0 1280 (-15450) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 1152 128 (-28920) (-15450)
    bound30030_1152 (by decide +kernel)

private theorem bound30030_1408 : SliceBound 30030 5760 (-100770) 106530 0 1408 (-62040) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 1280 128 (-15450) (-62040)
    bound30030_1280 (by decide +kernel)

private theorem bound30030_1536 : SliceBound 30030 5760 (-100770) 106530 0 1536 (-48570) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 1408 128 (-62040) (-48570)
    bound30030_1408 (by decide +kernel)

private theorem bound30030_1664 : SliceBound 30030 5760 (-100770) 106530 0 1664 (-5070) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 1536 128 (-48570) (-5070)
    bound30030_1536 (by decide +kernel)

private theorem bound30030_1792 : SliceBound 30030 5760 (-100770) 106530 0 1792 (38430) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 1664 128 (-5070) (38430)
    bound30030_1664 (by decide +kernel)

private theorem bound30030_1920 : SliceBound 30030 5760 (-100770) 106530 0 1920 (21870) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 1792 128 (38430) (21870)
    bound30030_1792 (by decide +kernel)

private theorem bound30030_2048 : SliceBound 30030 5760 (-100770) 106530 0 2048 (5310) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 1920 128 (21870) (5310)
    bound30030_1920 (by decide +kernel)

private theorem bound30030_2176 : SliceBound 30030 5760 (-100770) 106530 0 2176 (-11250) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 2048 128 (5310) (-11250)
    bound30030_2048 (by decide +kernel)

private theorem bound30030_2304 : SliceBound 30030 5760 (-100770) 106530 0 2304 (2220) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 2176 128 (-11250) (2220)
    bound30030_2176 (by decide +kernel)

private theorem bound30030_2432 : SliceBound 30030 5760 (-100770) 106530 0 2432 (15690) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 2304 128 (2220) (15690)
    bound30030_2304 (by decide +kernel)

private theorem bound30030_2560 : SliceBound 30030 5760 (-100770) 106530 0 2560 (-870) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 2432 128 (15690) (-870)
    bound30030_2432 (by decide +kernel)

private theorem bound30030_2688 : SliceBound 30030 5760 (-100770) 106530 0 2688 (-17430) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 2560 128 (-870) (-17430)
    bound30030_2560 (by decide +kernel)

private theorem bound30030_2816 : SliceBound 30030 5760 (-100770) 106530 0 2816 (26070) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 2688 128 (-17430) (26070)
    bound30030_2688 (by decide +kernel)

private theorem bound30030_2944 : SliceBound 30030 5760 (-100770) 106530 0 2944 (39540) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 2816 128 (26070) (39540)
    bound30030_2816 (by decide +kernel)

private theorem bound30030_3072 : SliceBound 30030 5760 (-100770) 106530 0 3072 (-7050) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 2944 128 (39540) (-7050)
    bound30030_2944 (by decide +kernel)

private theorem bound30030_3200 : SliceBound 30030 5760 (-100770) 106530 0 3200 (6420) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 3072 128 (-7050) (6420)
    bound30030_3072 (by decide +kernel)

private theorem bound30030_3328 : SliceBound 30030 5760 (-100770) 106530 0 3328 (-10140) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 3200 128 (6420) (-10140)
    bound30030_3200 (by decide +kernel)

private theorem bound30030_3456 : SliceBound 30030 5760 (-100770) 106530 0 3456 (-26700) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 3328 128 (-10140) (-26700)
    bound30030_3328 (by decide +kernel)

private theorem bound30030_3584 : SliceBound 30030 5760 (-100770) 106530 0 3584 (-13230) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 3456 128 (-26700) (-13230)
    bound30030_3456 (by decide +kernel)

private theorem bound30030_3712 : SliceBound 30030 5760 (-100770) 106530 0 3712 (-29790) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 3584 128 (-13230) (-29790)
    bound30030_3584 (by decide +kernel)

private theorem bound30030_3840 : SliceBound 30030 5760 (-100770) 106530 0 3840 (-16320) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 3712 128 (-29790) (-16320)
    bound30030_3712 (by decide +kernel)

private theorem bound30030_3968 : SliceBound 30030 5760 (-100770) 106530 0 3968 (27180) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 3840 128 (-16320) (27180)
    bound30030_3840 (by decide +kernel)

private theorem bound30030_4096 : SliceBound 30030 5760 (-100770) 106530 0 4096 (10620) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 3968 128 (27180) (10620)
    bound30030_3968 (by decide +kernel)

private theorem bound30030_4224 : SliceBound 30030 5760 (-100770) 106530 0 4224 (-5940) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 4096 128 (10620) (-5940)
    bound30030_4096 (by decide +kernel)

private theorem bound30030_4352 : SliceBound 30030 5760 (-100770) 106530 0 4352 (37560) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 4224 128 (-5940) (37560)
    bound30030_4224 (by decide +kernel)

private theorem bound30030_4480 : SliceBound 30030 5760 (-100770) 106530 0 4480 (21000) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 4352 128 (37560) (21000)
    bound30030_4352 (by decide +kernel)

private theorem bound30030_4608 : SliceBound 30030 5760 (-100770) 106530 0 4608 (64500) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 4480 128 (21000) (64500)
    bound30030_4480 (by decide +kernel)

private theorem bound30030_4736 : SliceBound 30030 5760 (-100770) 106530 0 4736 (77970) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 4608 128 (64500) (77970)
    bound30030_4608 (by decide +kernel)

private theorem bound30030_4864 : SliceBound 30030 5760 (-100770) 106530 0 4864 (31380) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 4736 128 (77970) (31380)
    bound30030_4736 (by decide +kernel)

private theorem bound30030_4992 : SliceBound 30030 5760 (-100770) 106530 0 4992 (-45240) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 4864 128 (31380) (-45240)
    bound30030_4864 (by decide +kernel)

private theorem bound30030_5120 : SliceBound 30030 5760 (-100770) 106530 0 5120 (-1740) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 4992 128 (-45240) (-1740)
    bound30030_4992 (by decide +kernel)

private theorem bound30030_5248 : SliceBound 30030 5760 (-100770) 106530 0 5248 (-48330) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 5120 128 (-1740) (-48330)
    bound30030_5120 (by decide +kernel)

private theorem bound30030_5376 : SliceBound 30030 5760 (-100770) 106530 0 5376 (-34860) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 5248 128 (-48330) (-34860)
    bound30030_5248 (by decide +kernel)

private theorem bound30030_5504 : SliceBound 30030 5760 (-100770) 106530 0 5504 (8640) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 5376 128 (-34860) (8640)
    bound30030_5376 (by decide +kernel)

private theorem bound30030_5632 : SliceBound 30030 5760 (-100770) 106530 0 5632 (-7920) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 5504 128 (8640) (-7920)
    bound30030_5504 (by decide +kernel)

private theorem bound30030_5760 : SliceBound 30030 5760 (-100770) 106530 0 5760 (-24480) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 5632 128 (-7920) (-24480)
    bound30030_5632 (by decide +kernel)

private theorem bound30030_5888 : SliceBound 30030 5760 (-100770) 106530 0 5888 (-41040) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 5760 128 (-24480) (-41040)
    bound30030_5760 (by decide +kernel)

private theorem bound30030_6016 : SliceBound 30030 5760 (-100770) 106530 0 6016 (2460) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 5888 128 (-41040) (2460)
    bound30030_5888 (by decide +kernel)

private theorem bound30030_6144 : SliceBound 30030 5760 (-100770) 106530 0 6144 (45960) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 6016 128 (2460) (45960)
    bound30030_6016 (by decide +kernel)

private theorem bound30030_6272 : SliceBound 30030 5760 (-100770) 106530 0 6272 (29400) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 6144 128 (45960) (29400)
    bound30030_6144 (by decide +kernel)

private theorem bound30030_6400 : SliceBound 30030 5760 (-100770) 106530 0 6400 (12840) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 6272 128 (29400) (12840)
    bound30030_6272 (by decide +kernel)

private theorem bound30030_6528 : SliceBound 30030 5760 (-100770) 106530 0 6528 (-3720) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 6400 128 (12840) (-3720)
    bound30030_6400 (by decide +kernel)

private theorem bound30030_6656 : SliceBound 30030 5760 (-100770) 106530 0 6656 (9750) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 6528 128 (-3720) (9750)
    bound30030_6528 (by decide +kernel)

private theorem bound30030_6784 : SliceBound 30030 5760 (-100770) 106530 0 6784 (53250) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 6656 128 (9750) (53250)
    bound30030_6656 (by decide +kernel)

private theorem bound30030_6912 : SliceBound 30030 5760 (-100770) 106530 0 6912 (36690) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 6784 128 (53250) (36690)
    bound30030_6784 (by decide +kernel)

private theorem bound30030_7040 : SliceBound 30030 5760 (-100770) 106530 0 7040 (80190) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 6912 128 (36690) (80190)
    bound30030_6912 (by decide +kernel)

private theorem bound30030_7168 : SliceBound 30030 5760 (-100770) 106530 0 7168 (3570) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 7040 128 (80190) (3570)
    bound30030_7040 (by decide +kernel)

private theorem bound30030_7296 : SliceBound 30030 5760 (-100770) 106530 0 7296 (-12990) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 7168 128 (3570) (-12990)
    bound30030_7168 (by decide +kernel)

private theorem bound30030_7424 : SliceBound 30030 5760 (-100770) 106530 0 7424 (480) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 7296 128 (-12990) (480)
    bound30030_7296 (by decide +kernel)

private theorem bound30030_7552 : SliceBound 30030 5760 (-100770) 106530 0 7552 (43980) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 7424 128 (480) (43980)
    bound30030_7424 (by decide +kernel)

private theorem bound30030_7680 : SliceBound 30030 5760 (-100770) 106530 0 7680 (-2610) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 7552 128 (43980) (-2610)
    bound30030_7552 (by decide +kernel)

private theorem bound30030_7808 : SliceBound 30030 5760 (-100770) 106530 0 7808 (10860) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 7680 128 (-2610) (10860)
    bound30030_7680 (by decide +kernel)

private theorem bound30030_7936 : SliceBound 30030 5760 (-100770) 106530 0 7936 (-5700) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 7808 128 (10860) (-5700)
    bound30030_7808 (by decide +kernel)

private theorem bound30030_8064 : SliceBound 30030 5760 (-100770) 106530 0 8064 (-22260) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 7936 128 (-5700) (-22260)
    bound30030_7936 (by decide +kernel)

private theorem bound30030_8192 : SliceBound 30030 5760 (-100770) 106530 0 8192 (-8790) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 8064 128 (-22260) (-8790)
    bound30030_8064 (by decide +kernel)

private theorem bound30030_8320 : SliceBound 30030 5760 (-100770) 106530 0 8320 (34710) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 8192 128 (-8790) (34710)
    bound30030_8192 (by decide +kernel)

private theorem bound30030_8448 : SliceBound 30030 5760 (-100770) 106530 0 8448 (48180) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 8320 128 (34710) (48180)
    bound30030_8320 (by decide +kernel)

private theorem bound30030_8576 : SliceBound 30030 5760 (-100770) 106530 0 8576 (1590) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 8448 128 (48180) (1590)
    bound30030_8448 (by decide +kernel)

private theorem bound30030_8704 : SliceBound 30030 5760 (-100770) 106530 0 8704 (15060) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 8576 128 (1590) (15060)
    bound30030_8576 (by decide +kernel)

private theorem bound30030_8832 : SliceBound 30030 5760 (-100770) 106530 0 8832 (-1500) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 8704 128 (15060) (-1500)
    bound30030_8704 (by decide +kernel)

private theorem bound30030_8960 : SliceBound 30030 5760 (-100770) 106530 0 8960 (11970) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 8832 128 (-1500) (11970)
    bound30030_8832 (by decide +kernel)

private theorem bound30030_9088 : SliceBound 30030 5760 (-100770) 106530 0 9088 (-4590) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 8960 128 (11970) (-4590)
    bound30030_8960 (by decide +kernel)

private theorem bound30030_9216 : SliceBound 30030 5760 (-100770) 106530 0 9216 (8880) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 9088 128 (-4590) (8880)
    bound30030_9088 (by decide +kernel)

private theorem bound30030_9344 : SliceBound 30030 5760 (-100770) 106530 0 9344 (52380) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 9216 128 (8880) (52380)
    bound30030_9216 (by decide +kernel)

private theorem bound30030_9472 : SliceBound 30030 5760 (-100770) 106530 0 9472 (5790) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 9344 128 (52380) (5790)
    bound30030_9344 (by decide +kernel)

private theorem bound30030_9600 : SliceBound 30030 5760 (-100770) 106530 0 9600 (-10770) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 9472 128 (5790) (-10770)
    bound30030_9472 (by decide +kernel)

private theorem bound30030_9728 : SliceBound 30030 5760 (-100770) 106530 0 9728 (2700) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 9600 128 (-10770) (2700)
    bound30030_9600 (by decide +kernel)

private theorem bound30030_9856 : SliceBound 30030 5760 (-100770) 106530 0 9856 (16170) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 9728 128 (2700) (16170)
    bound30030_9728 (by decide +kernel)

private theorem bound30030_9984 : SliceBound 30030 5760 (-100770) 106530 0 9984 (29640) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 9856 128 (16170) (29640)
    bound30030_9856 (by decide +kernel)

private theorem bound30030_10112 : SliceBound 30030 5760 (-100770) 106530 0 10112 (13080) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 9984 128 (29640) (13080)
    bound30030_9984 (by decide +kernel)

private theorem bound30030_10240 : SliceBound 30030 5760 (-100770) 106530 0 10240 (-3480) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 10112 128 (13080) (-3480)
    bound30030_10112 (by decide +kernel)

private theorem bound30030_10368 : SliceBound 30030 5760 (-100770) 106530 0 10368 (40020) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 10240 128 (-3480) (40020)
    bound30030_10240 (by decide +kernel)

private theorem bound30030_10496 : SliceBound 30030 5760 (-100770) 106530 0 10496 (23460) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 10368 128 (40020) (23460)
    bound30030_10368 (by decide +kernel)

private theorem bound30030_10624 : SliceBound 30030 5760 (-100770) 106530 0 10624 (36930) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 10496 128 (23460) (36930)
    bound30030_10496 (by decide +kernel)

private theorem bound30030_10752 : SliceBound 30030 5760 (-100770) 106530 0 10752 (20370) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 10624 128 (36930) (20370)
    bound30030_10624 (by decide +kernel)

private theorem bound30030_10880 : SliceBound 30030 5760 (-100770) 106530 0 10880 (33840) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 10752 128 (20370) (33840)
    bound30030_10752 (by decide +kernel)

private theorem bound30030_11008 : SliceBound 30030 5760 (-100770) 106530 0 11008 (47310) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 10880 128 (33840) (47310)
    bound30030_10880 (by decide +kernel)

private theorem bound30030_11136 : SliceBound 30030 5760 (-100770) 106530 0 11136 (30750) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 11008 128 (47310) (30750)
    bound30030_11008 (by decide +kernel)

private theorem bound30030_11264 : SliceBound 30030 5760 (-100770) 106530 0 11264 (-15840) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 11136 128 (30750) (-15840)
    bound30030_11136 (by decide +kernel)

private theorem bound30030_11392 : SliceBound 30030 5760 (-100770) 106530 0 11392 (27660) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 11264 128 (-15840) (27660)
    bound30030_11264 (by decide +kernel)

private theorem bound30030_11520 : SliceBound 30030 5760 (-100770) 106530 0 11520 (11100) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 11392 128 (27660) (11100)
    bound30030_11392 (by decide +kernel)

private theorem bound30030_11648 : SliceBound 30030 5760 (-100770) 106530 0 11648 (24570) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 11520 128 (11100) (24570)
    bound30030_11520 (by decide +kernel)

private theorem bound30030_11776 : SliceBound 30030 5760 (-100770) 106530 0 11776 (-22020) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 11648 128 (24570) (-22020)
    bound30030_11648 (by decide +kernel)

private theorem bound30030_11904 : SliceBound 30030 5760 (-100770) 106530 0 11904 (-8550) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 11776 128 (-22020) (-8550)
    bound30030_11776 (by decide +kernel)

private theorem bound30030_12032 : SliceBound 30030 5760 (-100770) 106530 0 12032 (4920) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 11904 128 (-8550) (4920)
    bound30030_11904 (by decide +kernel)

private theorem bound30030_12160 : SliceBound 30030 5760 (-100770) 106530 0 12160 (18390) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 12032 128 (4920) (18390)
    bound30030_12032 (by decide +kernel)

private theorem bound30030_12288 : SliceBound 30030 5760 (-100770) 106530 0 12288 (1830) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 12160 128 (18390) (1830)
    bound30030_12160 (by decide +kernel)

private theorem bound30030_12416 : SliceBound 30030 5760 (-100770) 106530 0 12416 (-14730) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 12288 128 (1830) (-14730)
    bound30030_12288 (by decide +kernel)

private theorem bound30030_12544 : SliceBound 30030 5760 (-100770) 106530 0 12544 (-1260) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 12416 128 (-14730) (-1260)
    bound30030_12416 (by decide +kernel)

private theorem bound30030_12672 : SliceBound 30030 5760 (-100770) 106530 0 12672 (42240) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 12544 128 (-1260) (42240)
    bound30030_12544 (by decide +kernel)

private theorem bound30030_12800 : SliceBound 30030 5760 (-100770) 106530 0 12800 (25680) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 12672 128 (42240) (25680)
    bound30030_12672 (by decide +kernel)

private theorem bound30030_12928 : SliceBound 30030 5760 (-100770) 106530 0 12928 (39150) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 12800 128 (25680) (39150)
    bound30030_12800 (by decide +kernel)

private theorem bound30030_13056 : SliceBound 30030 5760 (-100770) 106530 0 13056 (52620) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 12928 128 (39150) (52620)
    bound30030_12928 (by decide +kernel)

private theorem bound30030_13184 : SliceBound 30030 5760 (-100770) 106530 0 13184 (6030) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 13056 128 (52620) (6030)
    bound30030_13056 (by decide +kernel)

private theorem bound30030_13312 : SliceBound 30030 5760 (-100770) 106530 0 13312 (19500) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 13184 128 (6030) (19500)
    bound30030_13184 (by decide +kernel)

private theorem bound30030_13440 : SliceBound 30030 5760 (-100770) 106530 0 13440 (-27090) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 13312 128 (19500) (-27090)
    bound30030_13312 (by decide +kernel)

private theorem bound30030_13568 : SliceBound 30030 5760 (-100770) 106530 0 13568 (-43650) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 13440 128 (-27090) (-43650)
    bound30030_13440 (by decide +kernel)

private theorem bound30030_13696 : SliceBound 30030 5760 (-100770) 106530 0 13696 (-30180) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 13568 128 (-43650) (-30180)
    bound30030_13568 (by decide +kernel)

private theorem bound30030_13824 : SliceBound 30030 5760 (-100770) 106530 0 13824 (-16710) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 13696 128 (-30180) (-16710)
    bound30030_13696 (by decide +kernel)

private theorem bound30030_13952 : SliceBound 30030 5760 (-100770) 106530 0 13952 (-3240) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 13824 128 (-16710) (-3240)
    bound30030_13824 (by decide +kernel)

private theorem bound30030_14080 : SliceBound 30030 5760 (-100770) 106530 0 14080 (-79860) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 13952 128 (-3240) (-79860)
    bound30030_13952 (by decide +kernel)

private theorem bound30030_14208 : SliceBound 30030 5760 (-100770) 106530 0 14208 (-66390) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 14080 128 (-79860) (-66390)
    bound30030_14080 (by decide +kernel)

private theorem bound30030_14336 : SliceBound 30030 5760 (-100770) 106530 0 14336 (-52920) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 14208 128 (-66390) (-52920)
    bound30030_14208 (by decide +kernel)

private theorem bound30030_14464 : SliceBound 30030 5760 (-100770) 106530 0 14464 (-39450) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 14336 128 (-52920) (-39450)
    bound30030_14336 (by decide +kernel)

private theorem bound30030_14592 : SliceBound 30030 5760 (-100770) 106530 0 14592 (-25980) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 14464 128 (-39450) (-25980)
    bound30030_14464 (by decide +kernel)

private theorem bound30030_14720 : SliceBound 30030 5760 (-100770) 106530 0 14720 (-12510) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 14592 128 (-25980) (-12510)
    bound30030_14592 (by decide +kernel)

private theorem bound30030_14848 : SliceBound 30030 5760 (-100770) 106530 0 14848 (-29070) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 14720 128 (-12510) (-29070)
    bound30030_14720 (by decide +kernel)

private theorem bound30030_14976 : SliceBound 30030 5760 (-100770) 106530 0 14976 (14430) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 14848 128 (-29070) (14430)
    bound30030_14848 (by decide +kernel)

private theorem bound30030_15104 : SliceBound 30030 5760 (-100770) 106530 0 15104 (-32160) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 14976 128 (14430) (-32160)
    bound30030_14976 (by decide +kernel)

private theorem bound30030_15232 : SliceBound 30030 5760 (-100770) 106530 0 15232 (11340) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 15104 128 (-32160) (11340)
    bound30030_15104 (by decide +kernel)

private theorem bound30030_15360 : SliceBound 30030 5760 (-100770) 106530 0 15360 (54840) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 15232 128 (11340) (54840)
    bound30030_15232 (by decide +kernel)

private theorem bound30030_15488 : SliceBound 30030 5760 (-100770) 106530 0 15488 (38280) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 15360 128 (54840) (38280)
    bound30030_15360 (by decide +kernel)

private theorem bound30030_15616 : SliceBound 30030 5760 (-100770) 106530 0 15616 (51750) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 15488 128 (38280) (51750)
    bound30030_15488 (by decide +kernel)

private theorem bound30030_15744 : SliceBound 30030 5760 (-100770) 106530 0 15744 (65220) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 15616 128 (51750) (65220)
    bound30030_15616 (by decide +kernel)

private theorem bound30030_15872 : SliceBound 30030 5760 (-100770) 106530 0 15872 (18630) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 15744 128 (65220) (18630)
    bound30030_15744 (by decide +kernel)

private theorem bound30030_16000 : SliceBound 30030 5760 (-100770) 106530 0 16000 (2070) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 15872 128 (18630) (2070)
    bound30030_15872 (by decide +kernel)

private theorem bound30030_16128 : SliceBound 30030 5760 (-100770) 106530 0 16128 (15540) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 16000 128 (2070) (15540)
    bound30030_16000 (by decide +kernel)

private theorem bound30030_16256 : SliceBound 30030 5760 (-100770) 106530 0 16256 (29010) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 16128 128 (15540) (29010)
    bound30030_16128 (by decide +kernel)

theorem bound30030_16384 : SliceBound 30030 5760 (-100770) 106530 0 16384 (12450) :=
  wheelSlice_extend 30030 5760 (-100770) 106530 16256 128 (29010) (12450)
    bound30030_16256 (by decide +kernel)

end LegendreP2.Proofs.H28
