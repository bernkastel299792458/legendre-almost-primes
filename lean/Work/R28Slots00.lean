import R28Core
import R28Legacy
import R28PartSQ00
import S9High.AbelGroup28_000
import S9High.AbelGroup28_001
import S9High.AbelGroup28_002
import S9High.AbelGroup28_003
import S9High.AbelGroup28_004
import S9High.AbelGroup28_005
import S9High.AbelGroup28_006
import S9High.AbelGroup28_007
import S9High.AbelGroup28_008
import S9High.AbelGroup28_009
import S9High.AbelGroup28_010
import S9High.AbelGroup28_011
import S9High.AbelGroup28_012
import S9High.AbelGroup28_013
import S9High.AbelGroup28_014
import S9High.AbelGroup28_015
import S9High.AbelGroup28_016
import S9High.AbelGroup28_017
import S9High.AbelGroup28_018
namespace ClearedRow28
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option Elab.async false
def tableR28Slots00 : List Entry := [
  ⟨0,fee0⟩,
  ⟨1,fee1⟩,
  ⟨2,fee2⟩,
  ⟨3,fee3⟩,
  ⟨4,fee4⟩,
  ⟨5,fee5⟩,
  ⟨6,fee6⟩,
  ⟨7,liftOld 7 (S9AbelCert.Row28Cell7.paid) (by decide +kernel)⟩,
  ⟨8,liftOld 8 (S9AbelCert.Row28Cell8.paid) (by decide +kernel)⟩,
  ⟨9,liftOld 9 (S9AbelCert.Row28Cell9.paid) (by decide +kernel)⟩,
  ⟨10,liftOld 10 (S9AbelCert.Row28Cell10.paid) (by decide +kernel)⟩,
  ⟨11,fee11⟩,
  ⟨12,fee12⟩,
  ⟨13,fee13⟩,
  ⟨14,liftOld 14 (S9AbelCert.Row28Cell14.paid) (by decide +kernel)⟩,
  ⟨15,liftOld 15 (S9AbelCert.Row28Cell15.paid) (by decide +kernel)⟩,
  ⟨16,liftOld 16 (S9AbelCert.Row28Cell16.paid) (by decide +kernel)⟩,
  ⟨17,liftOld 17 (S9AbelCert.Row28Cell17.paid) (by decide +kernel)⟩,
  ⟨18,liftOld 18 (S9AbelCert.Row28Cell18.paid) (by decide +kernel)⟩,
  ⟨19,fee19⟩,
  ⟨20,liftOld 20 (S9AbelCert.Row28Cell20.paid) (by decide +kernel)⟩,
  ⟨21,liftOld 21 (S9AbelCert.Row28Cell21.paid) (by decide +kernel)⟩,
  ⟨22,liftOld 22 (S9AbelCert.Row28Cell22.paid) (by decide +kernel)⟩,
  ⟨23,liftOld 23 (S9AbelCert.Row28Cell23.paid) (by decide +kernel)⟩,
  ⟨24,liftOld 24 (S9AbelCert.Row28Cell24.paid) (by decide +kernel)⟩,
  ⟨25,liftOld 25 (S9AbelCert.Row28Cell25.paid) (by decide +kernel)⟩,
  ⟨26,liftOld 26 (S9AbelCert.Row28Cell26.paid) (by decide +kernel)⟩,
  ⟨27,liftOld 27 (S9AbelCert.Row28Cell27.paid) (by decide +kernel)⟩,
  ⟨28,liftOld 28 (S9AbelCert.Row28Cell28.paid) (by decide +kernel)⟩,
  ⟨29,liftOld 29 (S9AbelCert.Row28Cell29.paid) (by decide +kernel)⟩,
  ⟨30,liftOld 30 (S9AbelCert.Row28Cell30.paid) (by decide +kernel)⟩,
  ⟨31,liftOld 31 (S9AbelCert.Row28Cell31.paid) (by decide +kernel)⟩,
  ⟨32,liftOld 32 (S9AbelCert.Row28Cell32.paid) (by decide +kernel)⟩,
  ⟨33,liftOld 33 (S9AbelCert.Row28Cell33.paid) (by decide +kernel)⟩,
  ⟨34,liftOld 34 (S9AbelCert.Row28Cell34.paid) (by decide +kernel)⟩,
  ⟨35,liftOld 35 (S9AbelCert.Row28Cell35.paid) (by decide +kernel)⟩,
  ⟨36,liftOld 36 (S9AbelCert.Row28Cell36.paid) (by decide +kernel)⟩,
  ⟨37,liftOld 37 (S9AbelCert.Row28Cell37.paid) (by decide +kernel)⟩,
  ⟨38,liftOld 38 (S9AbelCert.Row28Cell38.paid) (by decide +kernel)⟩,
  ⟨39,liftOld 39 (S9AbelCert.Row28Cell39.paid) (by decide +kernel)⟩,
  ⟨40,liftOld 40 (S9AbelCert.Row28Cell40.paid) (by decide +kernel)⟩,
  ⟨41,liftOld 41 (S9AbelCert.Row28Cell41.paid) (by decide +kernel)⟩,
  ⟨42,liftOld 42 (S9AbelCert.Row28Cell42.paid) (by decide +kernel)⟩,
  ⟨43,liftOld 43 (S9AbelCert.Row28Cell43.paid) (by decide +kernel)⟩,
  ⟨44,liftOld 44 (S9AbelCert.Row28Cell44.paid) (by decide +kernel)⟩,
  ⟨45,liftOld 45 (S9AbelCert.Row28Cell45.paid) (by decide +kernel)⟩,
  ⟨46,liftOld 46 (S9AbelCert.Row28Cell46.paid) (by decide +kernel)⟩,
  ⟨47,liftOld 47 (S9AbelCert.Row28Cell47.paid) (by decide +kernel)⟩,
  ⟨48,liftOld 48 (S9AbelCert.Row28Cell48.paid) (by decide +kernel)⟩,
  ⟨49,liftOld 49 (S9AbelCert.Row28Cell49.paid) (by decide +kernel)⟩,
  ⟨50,liftOld 50 (S9AbelCert.Row28Cell50.paid) (by decide +kernel)⟩,
  ⟨51,liftOld 51 (S9AbelCert.Row28Cell51.paid) (by decide +kernel)⟩,
  ⟨52,liftOld 52 (S9AbelCert.Row28Cell52.paid) (by decide +kernel)⟩,
  ⟨53,liftOld 53 (S9AbelCert.Row28Cell53.paid) (by decide +kernel)⟩,
  ⟨54,liftOld 54 (S9AbelCert.Row28Cell54.paid) (by decide +kernel)⟩,
  ⟨55,liftOld 55 (S9AbelCert.Row28Cell55.paid) (by decide +kernel)⟩,
  ⟨56,liftOld 56 (S9AbelCert.Row28Cell56.paid) (by decide +kernel)⟩,
  ⟨57,liftOld 57 (S9AbelCert.Row28Cell57.paid) (by decide +kernel)⟩,
  ⟨58,liftOld 58 (S9AbelCert.Row28Cell58.paid) (by decide +kernel)⟩,
  ⟨59,liftOld 59 (S9AbelCert.Row28Cell59.paid) (by decide +kernel)⟩,
  ⟨60,liftOld 60 (S9AbelCert.Row28Cell60.paid) (by decide +kernel)⟩,
  ⟨61,liftOld 61 (S9AbelCert.Row28Cell61.paid) (by decide +kernel)⟩,
  ⟨62,liftOld 62 (S9AbelCert.Row28Cell62.paid) (by decide +kernel)⟩,
  ⟨63,liftOld 63 (S9AbelCert.Row28Cell63.paid) (by decide +kernel)⟩,
  ⟨64,liftOld 64 (S9AbelCert.Row28Cell64.paid) (by decide +kernel)⟩,
  ⟨65,liftOld 65 (S9AbelCert.Row28Cell65.paid) (by decide +kernel)⟩,
  ⟨66,liftOld 66 (S9AbelCert.Row28Cell66.paid) (by decide +kernel)⟩,
  ⟨67,liftOld 67 (S9AbelCert.Row28Cell67.paid) (by decide +kernel)⟩,
  ⟨68,liftOld 68 (S9AbelCert.Row28Cell68.paid) (by decide +kernel)⟩,
  ⟨69,liftOld 69 (S9AbelCert.Row28Cell69.paid) (by decide +kernel)⟩,
  ⟨70,liftOld 70 (S9AbelCert.Row28Cell70.paid) (by decide +kernel)⟩,
  ⟨71,liftOld 71 (S9AbelCert.Row28Cell71.paid) (by decide +kernel)⟩,
  ⟨72,liftOld 72 (S9AbelCert.Row28Cell72.paid) (by decide +kernel)⟩,
  ⟨73,liftOld 73 (S9AbelCert.Row28Cell73.paid) (by decide +kernel)⟩,
  ⟨74,liftOld 74 (S9AbelCert.Row28Cell74.paid) (by decide +kernel)⟩,
  ⟨75,liftOld 75 (S9AbelCert.Row28Cell75.paid) (by decide +kernel)⟩,
  ⟨76,liftOld 76 (S9AbelCert.Row28Cell76.paid) (by decide +kernel)⟩,
  ⟨77,liftOld 77 (S9AbelCert.Row28Cell77.paid) (by decide +kernel)⟩,
  ⟨78,liftOld 78 (S9AbelCert.Row28Cell78.paid) (by decide +kernel)⟩,
  ⟨79,liftOld 79 (S9AbelCert.Row28Cell79.paid) (by decide +kernel)⟩,
  ⟨80,liftOld 80 (S9AbelCert.Row28Cell80.paid) (by decide +kernel)⟩,
  ⟨81,liftOld 81 (S9AbelCert.Row28Cell81.paid) (by decide +kernel)⟩,
  ⟨82,liftOld 82 (S9AbelCert.Row28Cell82.paid) (by decide +kernel)⟩,
  ⟨83,liftOld 83 (S9AbelCert.Row28Cell83.paid) (by decide +kernel)⟩,
  ⟨84,liftOld 84 (S9AbelCert.Row28Cell84.paid) (by decide +kernel)⟩,
  ⟨85,liftOld 85 (S9AbelCert.Row28Cell85.paid) (by decide +kernel)⟩,
  ⟨86,liftOld 86 (S9AbelCert.Row28Cell86.paid) (by decide +kernel)⟩,
  ⟨87,liftOld 87 (S9AbelCert.Row28Cell87.paid) (by decide +kernel)⟩,
  ⟨88,liftOld 88 (S9AbelCert.Row28Cell88.paid) (by decide +kernel)⟩,
  ⟨89,liftOld 89 (S9AbelCert.Row28Cell89.paid) (by decide +kernel)⟩,
  ⟨90,liftOld 90 (S9AbelCert.Row28Cell90.paid) (by decide +kernel)⟩,
  ⟨91,liftOld 91 (S9AbelCert.Row28Cell91.paid) (by decide +kernel)⟩,
  ⟨92,liftOld 92 (S9AbelCert.Row28Cell92.paid) (by decide +kernel)⟩,
  ⟨93,liftOld 93 (S9AbelCert.Row28Cell93.paid) (by decide +kernel)⟩,
  ⟨94,liftOld 94 (S9AbelCert.Row28Cell94.paid) (by decide +kernel)⟩,
  ⟨95,liftOld 95 (S9AbelCert.Row28Cell95.paid) (by decide +kernel)⟩,
  ⟨96,liftOld 96 (S9AbelCert.Row28Cell96.paid) (by decide +kernel)⟩,
  ⟨97,liftOld 97 (S9AbelCert.Row28Cell97.paid) (by decide +kernel)⟩,
  ⟨98,liftOld 98 (S9AbelCert.Row28Cell98.paid) (by decide +kernel)⟩,
  ⟨99,liftOld 99 (S9AbelCert.Row28Cell99.paid) (by decide +kernel)⟩,
  ⟨100,liftOld 100 (S9AbelCert.Row28Cell100.paid) (by decide +kernel)⟩,
  ⟨101,liftOld 101 (S9AbelCert.Row28Cell101.paid) (by decide +kernel)⟩,
  ⟨102,liftOld 102 (S9AbelCert.Row28Cell102.paid) (by decide +kernel)⟩,
  ⟨103,liftOld 103 (S9AbelCert.Row28Cell103.paid) (by decide +kernel)⟩,
  ⟨104,liftOld 104 (S9AbelCert.Row28Cell104.paid) (by decide +kernel)⟩,
  ⟨105,liftOld 105 (S9AbelCert.Row28Cell105.paid) (by decide +kernel)⟩,
  ⟨106,liftOld 106 (S9AbelCert.Row28Cell106.paid) (by decide +kernel)⟩,
  ⟨107,liftOld 107 (S9AbelCert.Row28Cell107.paid) (by decide +kernel)⟩,
  ⟨108,liftOld 108 (S9AbelCert.Row28Cell108.paid) (by decide +kernel)⟩,
  ⟨109,liftOld 109 (S9AbelCert.Row28Cell109.paid) (by decide +kernel)⟩,
  ⟨110,liftOld 110 (S9AbelCert.Row28Cell110.paid) (by decide +kernel)⟩,
  ⟨111,liftOld 111 (S9AbelCert.Row28Cell111.paid) (by decide +kernel)⟩,
  ⟨112,liftOld 112 (S9AbelCert.Row28Cell112.paid) (by decide +kernel)⟩,
  ⟨113,liftOld 113 (S9AbelCert.Row28Cell113.paid) (by decide +kernel)⟩,
  ⟨114,liftOld 114 (S9AbelCert.Row28Cell114.paid) (by decide +kernel)⟩,
  ⟨115,liftOld 115 (S9AbelCert.Row28Cell115.paid) (by decide +kernel)⟩,
  ⟨116,liftOld 116 (S9AbelCert.Row28Cell116.paid) (by decide +kernel)⟩,
  ⟨117,liftOld 117 (S9AbelCert.Row28Cell117.paid) (by decide +kernel)⟩,
  ⟨118,liftOld 118 (S9AbelCert.Row28Cell118.paid) (by decide +kernel)⟩,
  ⟨119,liftOld 119 (S9AbelCert.Row28Cell119.paid) (by decide +kernel)⟩]
#print axioms tableR28Slots00
end ClearedRow28
