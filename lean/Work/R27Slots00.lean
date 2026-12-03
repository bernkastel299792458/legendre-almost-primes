import R27Core
import R27Legacy
import R27PartSQ00
import S9High.Abel27Cell55
import S9High.AbelGroup27_000
import S9High.AbelGroup27_001
import S9High.AbelGroup27_002
import S9High.AbelGroup27_003
import S9High.AbelGroup27_004
import S9High.AbelGroup27_005
import S9High.AbelGroup27_006
import S9High.AbelGroup27_007
import S9High.AbelGroup27_008
import S9High.AbelGroup27_009
import S9High.AbelGroup27_010
import S9High.AbelGroup27_011
import S9High.AbelGroup27_012
import S9High.AbelGroup27_013
import S9High.AbelGroup27_014
import S9High.AbelGroup27_015
import S9High.AbelGroup27_016
import S9High.AbelGroup27_017
import S9High.AbelGroup27_018
import S9High.Restricted27Cell11
namespace ClearedRow27
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option Elab.async false
def tableR27Slots00 : List Entry := [
  ⟨0,fee0⟩,
  ⟨1,fee1⟩,
  ⟨2,liftOld 2 (S9AbelCert.Row27Cell2.paid) (by decide +kernel)⟩,
  ⟨3,liftOld 3 (S9AbelCert.Row27Cell3.paid) (by decide +kernel)⟩,
  ⟨4,fee4⟩,
  ⟨5,fee5⟩,
  ⟨6,liftOld 6 (S9AbelCert.Row27Cell6.paid) (by decide +kernel)⟩,
  ⟨7,liftOld 7 (S9AbelCert.Row27Cell7.paid) (by decide +kernel)⟩,
  ⟨8,liftOld 8 (S9AbelCert.Row27Cell8.paid) (by decide +kernel)⟩,
  ⟨9,liftOld 9 (S9AbelCert.Row27Cell9.paid) (by decide +kernel)⟩,
  ⟨10,liftOld 10 (S9AbelCert.Row27Cell10.paid) (by decide +kernel)⟩,
  ⟨11,liftOld 11 (S9RestrictedCert.Row27Cell11.paid) (by decide +kernel)⟩,
  ⟨12,liftOld 12 (S9AbelCert.Row27Cell12.paid) (by decide +kernel)⟩,
  ⟨13,liftOld 13 (S9AbelCert.Row27Cell13.paid) (by decide +kernel)⟩,
  ⟨14,liftOld 14 (S9AbelCert.Row27Cell14.paid) (by decide +kernel)⟩,
  ⟨15,liftOld 15 (S9AbelCert.Row27Cell15.paid) (by decide +kernel)⟩,
  ⟨16,liftOld 16 (S9AbelCert.Row27Cell16.paid) (by decide +kernel)⟩,
  ⟨17,liftOld 17 (S9AbelCert.Row27Cell17.paid) (by decide +kernel)⟩,
  ⟨18,liftOld 18 (S9AbelCert.Row27Cell18.paid) (by decide +kernel)⟩,
  ⟨19,liftOld 19 (S9AbelCert.Row27Cell19.paid) (by decide +kernel)⟩,
  ⟨20,liftOld 20 (S9AbelCert.Row27Cell20.paid) (by decide +kernel)⟩,
  ⟨21,liftOld 21 (S9AbelCert.Row27Cell21.paid) (by decide +kernel)⟩,
  ⟨22,liftOld 22 (S9AbelCert.Row27Cell22.paid) (by decide +kernel)⟩,
  ⟨23,liftOld 23 (S9AbelCert.Row27Cell23.paid) (by decide +kernel)⟩,
  ⟨24,liftOld 24 (S9AbelCert.Row27Cell24.paid) (by decide +kernel)⟩,
  ⟨25,liftOld 25 (S9AbelCert.Row27Cell25.paid) (by decide +kernel)⟩,
  ⟨26,liftOld 26 (S9AbelCert.Row27Cell26.paid) (by decide +kernel)⟩,
  ⟨27,liftOld 27 (S9AbelCert.Row27Cell27.paid) (by decide +kernel)⟩,
  ⟨28,liftOld 28 (S9AbelCert.Row27Cell28.paid) (by decide +kernel)⟩,
  ⟨29,liftOld 29 (S9AbelCert.Row27Cell29.paid) (by decide +kernel)⟩,
  ⟨30,liftOld 30 (S9AbelCert.Row27Cell30.paid) (by decide +kernel)⟩,
  ⟨31,liftOld 31 (S9AbelCert.Row27Cell31.paid) (by decide +kernel)⟩,
  ⟨32,liftOld 32 (S9AbelCert.Row27Cell32.paid) (by decide +kernel)⟩,
  ⟨33,liftOld 33 (S9AbelCert.Row27Cell33.paid) (by decide +kernel)⟩,
  ⟨34,liftOld 34 (S9AbelCert.Row27Cell34.paid) (by decide +kernel)⟩,
  ⟨35,liftOld 35 (S9AbelCert.Row27Cell35.paid) (by decide +kernel)⟩,
  ⟨36,liftOld 36 (S9AbelCert.Row27Cell36.paid) (by decide +kernel)⟩,
  ⟨37,liftOld 37 (S9AbelCert.Row27Cell37.paid) (by decide +kernel)⟩,
  ⟨38,liftOld 38 (S9AbelCert.Row27Cell38.paid) (by decide +kernel)⟩,
  ⟨39,liftOld 39 (S9AbelCert.Row27Cell39.paid) (by decide +kernel)⟩,
  ⟨40,liftOld 40 (S9AbelCert.Row27Cell40.paid) (by decide +kernel)⟩,
  ⟨41,liftOld 41 (S9AbelCert.Row27Cell41.paid) (by decide +kernel)⟩,
  ⟨42,liftOld 42 (S9AbelCert.Row27Cell42.paid) (by decide +kernel)⟩,
  ⟨43,liftOld 43 (S9AbelCert.Row27Cell43.paid) (by decide +kernel)⟩,
  ⟨44,liftOld 44 (S9AbelCert.Row27Cell44.paid) (by decide +kernel)⟩,
  ⟨45,liftOld 45 (S9AbelCert.Row27Cell45.paid) (by decide +kernel)⟩,
  ⟨46,liftOld 46 (S9AbelCert.Row27Cell46.paid) (by decide +kernel)⟩,
  ⟨47,liftOld 47 (S9AbelCert.Row27Cell47.paid) (by decide +kernel)⟩,
  ⟨48,liftOld 48 (S9AbelCert.Row27Cell48.paid) (by decide +kernel)⟩,
  ⟨49,liftOld 49 (S9AbelCert.Row27Cell49.paid) (by decide +kernel)⟩,
  ⟨50,liftOld 50 (S9AbelCert.Row27Cell50.paid) (by decide +kernel)⟩,
  ⟨51,liftOld 51 (S9AbelCert.Row27Cell51.paid) (by decide +kernel)⟩,
  ⟨52,liftOld 52 (S9AbelCert.Row27Cell52.paid) (by decide +kernel)⟩,
  ⟨53,liftOld 53 (S9AbelCert.Row27Cell53.paid) (by decide +kernel)⟩,
  ⟨54,liftOld 54 (S9AbelCert.Row27Cell54.paid) (by decide +kernel)⟩,
  ⟨55,liftOld 55 (S9AbelCert.Row27Cell55.paid) (by decide +kernel)⟩,
  ⟨56,liftOld 56 (S9AbelCert.Row27Cell56.paid) (by decide +kernel)⟩,
  ⟨57,liftOld 57 (S9AbelCert.Row27Cell57.paid) (by decide +kernel)⟩,
  ⟨58,liftOld 58 (S9AbelCert.Row27Cell58.paid) (by decide +kernel)⟩,
  ⟨59,liftOld 59 (S9AbelCert.Row27Cell59.paid) (by decide +kernel)⟩,
  ⟨60,liftOld 60 (S9AbelCert.Row27Cell60.paid) (by decide +kernel)⟩,
  ⟨61,liftOld 61 (S9AbelCert.Row27Cell61.paid) (by decide +kernel)⟩,
  ⟨62,liftOld 62 (S9AbelCert.Row27Cell62.paid) (by decide +kernel)⟩,
  ⟨63,liftOld 63 (S9AbelCert.Row27Cell63.paid) (by decide +kernel)⟩,
  ⟨64,liftOld 64 (S9AbelCert.Row27Cell64.paid) (by decide +kernel)⟩,
  ⟨65,liftOld 65 (S9AbelCert.Row27Cell65.paid) (by decide +kernel)⟩,
  ⟨66,liftOld 66 (S9AbelCert.Row27Cell66.paid) (by decide +kernel)⟩,
  ⟨67,liftOld 67 (S9AbelCert.Row27Cell67.paid) (by decide +kernel)⟩,
  ⟨68,liftOld 68 (S9AbelCert.Row27Cell68.paid) (by decide +kernel)⟩,
  ⟨69,liftOld 69 (S9AbelCert.Row27Cell69.paid) (by decide +kernel)⟩,
  ⟨70,liftOld 70 (S9AbelCert.Row27Cell70.paid) (by decide +kernel)⟩,
  ⟨71,liftOld 71 (S9AbelCert.Row27Cell71.paid) (by decide +kernel)⟩,
  ⟨72,liftOld 72 (S9AbelCert.Row27Cell72.paid) (by decide +kernel)⟩,
  ⟨73,liftOld 73 (S9AbelCert.Row27Cell73.paid) (by decide +kernel)⟩,
  ⟨74,liftOld 74 (S9AbelCert.Row27Cell74.paid) (by decide +kernel)⟩,
  ⟨75,liftOld 75 (S9AbelCert.Row27Cell75.paid) (by decide +kernel)⟩,
  ⟨76,liftOld 76 (S9AbelCert.Row27Cell76.paid) (by decide +kernel)⟩,
  ⟨77,liftOld 77 (S9AbelCert.Row27Cell77.paid) (by decide +kernel)⟩,
  ⟨78,liftOld 78 (S9AbelCert.Row27Cell78.paid) (by decide +kernel)⟩,
  ⟨79,liftOld 79 (S9AbelCert.Row27Cell79.paid) (by decide +kernel)⟩,
  ⟨80,liftOld 80 (S9AbelCert.Row27Cell80.paid) (by decide +kernel)⟩,
  ⟨81,liftOld 81 (S9AbelCert.Row27Cell81.paid) (by decide +kernel)⟩,
  ⟨82,liftOld 82 (S9AbelCert.Row27Cell82.paid) (by decide +kernel)⟩,
  ⟨83,liftOld 83 (S9AbelCert.Row27Cell83.paid) (by decide +kernel)⟩,
  ⟨84,liftOld 84 (S9AbelCert.Row27Cell84.paid) (by decide +kernel)⟩,
  ⟨85,liftOld 85 (S9AbelCert.Row27Cell85.paid) (by decide +kernel)⟩,
  ⟨86,liftOld 86 (S9AbelCert.Row27Cell86.paid) (by decide +kernel)⟩,
  ⟨87,liftOld 87 (S9AbelCert.Row27Cell87.paid) (by decide +kernel)⟩,
  ⟨88,liftOld 88 (S9AbelCert.Row27Cell88.paid) (by decide +kernel)⟩,
  ⟨89,liftOld 89 (S9AbelCert.Row27Cell89.paid) (by decide +kernel)⟩,
  ⟨90,liftOld 90 (S9AbelCert.Row27Cell90.paid) (by decide +kernel)⟩,
  ⟨91,liftOld 91 (S9AbelCert.Row27Cell91.paid) (by decide +kernel)⟩,
  ⟨92,liftOld 92 (S9AbelCert.Row27Cell92.paid) (by decide +kernel)⟩,
  ⟨93,liftOld 93 (S9AbelCert.Row27Cell93.paid) (by decide +kernel)⟩,
  ⟨94,liftOld 94 (S9AbelCert.Row27Cell94.paid) (by decide +kernel)⟩,
  ⟨95,liftOld 95 (S9AbelCert.Row27Cell95.paid) (by decide +kernel)⟩,
  ⟨96,liftOld 96 (S9AbelCert.Row27Cell96.paid) (by decide +kernel)⟩,
  ⟨97,liftOld 97 (S9AbelCert.Row27Cell97.paid) (by decide +kernel)⟩,
  ⟨98,liftOld 98 (S9AbelCert.Row27Cell98.paid) (by decide +kernel)⟩,
  ⟨99,liftOld 99 (S9AbelCert.Row27Cell99.paid) (by decide +kernel)⟩,
  ⟨100,liftOld 100 (S9AbelCert.Row27Cell100.paid) (by decide +kernel)⟩,
  ⟨101,liftOld 101 (S9AbelCert.Row27Cell101.paid) (by decide +kernel)⟩,
  ⟨102,liftOld 102 (S9AbelCert.Row27Cell102.paid) (by decide +kernel)⟩,
  ⟨103,liftOld 103 (S9AbelCert.Row27Cell103.paid) (by decide +kernel)⟩,
  ⟨104,liftOld 104 (S9AbelCert.Row27Cell104.paid) (by decide +kernel)⟩,
  ⟨105,liftOld 105 (S9AbelCert.Row27Cell105.paid) (by decide +kernel)⟩,
  ⟨106,liftOld 106 (S9AbelCert.Row27Cell106.paid) (by decide +kernel)⟩,
  ⟨107,liftOld 107 (S9AbelCert.Row27Cell107.paid) (by decide +kernel)⟩,
  ⟨108,liftOld 108 (S9AbelCert.Row27Cell108.paid) (by decide +kernel)⟩,
  ⟨109,liftOld 109 (S9AbelCert.Row27Cell109.paid) (by decide +kernel)⟩,
  ⟨110,liftOld 110 (S9AbelCert.Row27Cell110.paid) (by decide +kernel)⟩,
  ⟨111,liftOld 111 (S9AbelCert.Row27Cell111.paid) (by decide +kernel)⟩,
  ⟨112,liftOld 112 (S9AbelCert.Row27Cell112.paid) (by decide +kernel)⟩,
  ⟨113,liftOld 113 (S9AbelCert.Row27Cell113.paid) (by decide +kernel)⟩,
  ⟨114,liftOld 114 (S9AbelCert.Row27Cell114.paid) (by decide +kernel)⟩,
  ⟨115,liftOld 115 (S9AbelCert.Row27Cell115.paid) (by decide +kernel)⟩,
  ⟨116,liftOld 116 (S9AbelCert.Row27Cell116.paid) (by decide +kernel)⟩,
  ⟨117,liftOld 117 (S9AbelCert.Row27Cell117.paid) (by decide +kernel)⟩,
  ⟨118,liftOld 118 (S9AbelCert.Row27Cell118.paid) (by decide +kernel)⟩,
  ⟨119,liftOld 119 (S9AbelCert.Row27Cell119.paid) (by decide +kernel)⟩]
#print axioms tableR27Slots00
end ClearedRow27
