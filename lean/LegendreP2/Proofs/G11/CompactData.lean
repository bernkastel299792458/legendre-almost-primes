import LegendreP2.Proofs.G11.CompactTables

/-! Integer checks for the width-1/64 auxiliary norm certificate.
The two fixed templates perform alternating transitions with factors 1 and
267/500. Separately stored suffix sums make every certificate check local. -/
namespace LegendreP2.Proofs.G11

def CompactDirect (src dst : CompactRow) (num den j : ℕ) : Prop :=
  den * (27*j*compactHeight src (j-64) + 100027*compactSuffix src (j-64)) ≤
    num*100000*j*compactHeight dst j

def CompactEndCheck (a j : ℕ) : Prop :=
  let m := j/8+1
  a*267^30*max 24 m*2833^m*10^15 ≤ 24*2^320*500^30*12391163*2500^m

private def suffixOK (r : CompactRow) (j : ℕ) : Prop :=
  compactHeight r j + compactSuffix r (j+1) ≤ compactSuffix r j

private def firstOK (j : ℕ) : Prop :=
  3*100027*64*compactScale ≤ (compactHeight .first j+compactScale)*100000*j

private def shortOK (r : CompactRow) (j : ℕ) : Prop :=
  3*100027*64*compactHeight r 192 ≤ 100000*j*compactHeight r j

private def cellOK (j : ℕ) : Prop :=
  suffixOK .first j ∧
  suffixOK .second j ∧
  suffixOK .third j ∧
  suffixOK .even j ∧
  suffixOK .odd j ∧
  (64 ≤ j → j < 192 → firstOK j) ∧
  (128 ≤ j → CompactDirect .first .second 1 1 j) ∧
  (192 ≤ j → CompactDirect .second .third 1 1 j) ∧
  (128 ≤ j → CompactDirect .third .even 1 1 j) ∧
  (192 ≤ j → CompactDirect .even .odd 1 1 j) ∧
  (128 ≤ j → CompactDirect .odd .even 267 500 j) ∧
  (64 ≤ j → j < 192 → shortOK .third j) ∧
  (64 ≤ j → j < 192 → shortOK .odd j) ∧
  (128 ≤ j → CompactEndCheck (compactHeight .even j) j)

private instance (j : ℕ) : Decidable (cellOK j) := by
  unfold cellOK suffixOK firstOK CompactDirect shortOK CompactEndCheck
  infer_instance

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

private theorem block000 : ∀ i : Fin 32, cellOK (0+i.val) := by decide +kernel
private theorem block001 : ∀ i : Fin 32, cellOK (32+i.val) := by decide +kernel
private theorem block002 : ∀ i : Fin 32, cellOK (64+i.val) := by decide +kernel
private theorem block003 : ∀ i : Fin 32, cellOK (96+i.val) := by decide +kernel
private theorem block004 : ∀ i : Fin 32, cellOK (128+i.val) := by decide +kernel
private theorem block005 : ∀ i : Fin 32, cellOK (160+i.val) := by decide +kernel
private theorem block006 : ∀ i : Fin 32, cellOK (192+i.val) := by decide +kernel
private theorem block007 : ∀ i : Fin 32, cellOK (224+i.val) := by decide +kernel
private theorem block008 : ∀ i : Fin 32, cellOK (256+i.val) := by decide +kernel
private theorem block009 : ∀ i : Fin 32, cellOK (288+i.val) := by decide +kernel
private theorem block010 : ∀ i : Fin 32, cellOK (320+i.val) := by decide +kernel
private theorem block011 : ∀ i : Fin 32, cellOK (352+i.val) := by decide +kernel
private theorem block012 : ∀ i : Fin 32, cellOK (384+i.val) := by decide +kernel
private theorem block013 : ∀ i : Fin 32, cellOK (416+i.val) := by decide +kernel
private theorem block014 : ∀ i : Fin 32, cellOK (448+i.val) := by decide +kernel
private theorem block015 : ∀ i : Fin 32, cellOK (480+i.val) := by decide +kernel
private theorem block016 : ∀ i : Fin 32, cellOK (512+i.val) := by decide +kernel
private theorem block017 : ∀ i : Fin 32, cellOK (544+i.val) := by decide +kernel
private theorem block018 : ∀ i : Fin 32, cellOK (576+i.val) := by decide +kernel
private theorem block019 : ∀ i : Fin 32, cellOK (608+i.val) := by decide +kernel
private theorem block020 : ∀ i : Fin 32, cellOK (640+i.val) := by decide +kernel
private theorem block021 : ∀ i : Fin 32, cellOK (672+i.val) := by decide +kernel
private theorem block022 : ∀ i : Fin 32, cellOK (704+i.val) := by decide +kernel
private theorem block023 : ∀ i : Fin 32, cellOK (736+i.val) := by decide +kernel
private theorem block024 : ∀ i : Fin 32, cellOK (768+i.val) := by decide +kernel
private theorem block025 : ∀ i : Fin 32, cellOK (800+i.val) := by decide +kernel
private theorem block026 : ∀ i : Fin 32, cellOK (832+i.val) := by decide +kernel
private theorem block027 : ∀ i : Fin 32, cellOK (864+i.val) := by decide +kernel
private theorem block028 : ∀ i : Fin 32, cellOK (896+i.val) := by decide +kernel
private theorem block029 : ∀ i : Fin 32, cellOK (928+i.val) := by decide +kernel
private theorem block030 : ∀ i : Fin 32, cellOK (960+i.val) := by decide +kernel
private theorem block031 : ∀ i : Fin 32, cellOK (992+i.val) := by decide +kernel
private theorem block032 : ∀ i : Fin 32, cellOK (1024+i.val) := by decide +kernel
private theorem block033 : ∀ i : Fin 32, cellOK (1056+i.val) := by decide +kernel
private theorem block034 : ∀ i : Fin 32, cellOK (1088+i.val) := by decide +kernel
private theorem block035 : ∀ i : Fin 32, cellOK (1120+i.val) := by decide +kernel
private theorem block036 : ∀ i : Fin 32, cellOK (1152+i.val) := by decide +kernel
private theorem block037 : ∀ i : Fin 32, cellOK (1184+i.val) := by decide +kernel
private theorem block038 : ∀ i : Fin 32, cellOK (1216+i.val) := by decide +kernel
private theorem block039 : ∀ i : Fin 32, cellOK (1248+i.val) := by decide +kernel
private theorem block040 : ∀ i : Fin 32, cellOK (1280+i.val) := by decide +kernel
private theorem block041 : ∀ i : Fin 32, cellOK (1312+i.val) := by decide +kernel
private theorem block042 : ∀ i : Fin 32, cellOK (1344+i.val) := by decide +kernel
private theorem block043 : ∀ i : Fin 32, cellOK (1376+i.val) := by decide +kernel
private theorem block044 : ∀ i : Fin 32, cellOK (1408+i.val) := by decide +kernel
private theorem block045 : ∀ i : Fin 32, cellOK (1440+i.val) := by decide +kernel
private theorem block046 : ∀ i : Fin 32, cellOK (1472+i.val) := by decide +kernel
private theorem block047 : ∀ i : Fin 32, cellOK (1504+i.val) := by decide +kernel
private theorem block048 : ∀ i : Fin 32, cellOK (1536+i.val) := by decide +kernel
private theorem block049 : ∀ i : Fin 32, cellOK (1568+i.val) := by decide +kernel
private theorem block050 : ∀ i : Fin 32, cellOK (1600+i.val) := by decide +kernel
private theorem block051 : ∀ i : Fin 32, cellOK (1632+i.val) := by decide +kernel
private theorem block052 : ∀ i : Fin 32, cellOK (1664+i.val) := by decide +kernel
private theorem block053 : ∀ i : Fin 32, cellOK (1696+i.val) := by decide +kernel
private theorem block054 : ∀ i : Fin 32, cellOK (1728+i.val) := by decide +kernel
private theorem block055 : ∀ i : Fin 32, cellOK (1760+i.val) := by decide +kernel
private theorem block056 : ∀ i : Fin 32, cellOK (1792+i.val) := by decide +kernel
private theorem block057 : ∀ i : Fin 32, cellOK (1824+i.val) := by decide +kernel
private theorem block058 : ∀ i : Fin 32, cellOK (1856+i.val) := by decide +kernel
private theorem block059 : ∀ i : Fin 32, cellOK (1888+i.val) := by decide +kernel
private theorem block060 : ∀ i : Fin 32, cellOK (1920+i.val) := by decide +kernel
private theorem block061 : ∀ i : Fin 32, cellOK (1952+i.val) := by decide +kernel
private theorem block062 : ∀ i : Fin 32, cellOK (1984+i.val) := by decide +kernel
private theorem block063 : ∀ i : Fin 32, cellOK (2016+i.val) := by decide +kernel
private theorem block064 : ∀ i : Fin 32, cellOK (2048+i.val) := by decide +kernel
private theorem block065 : ∀ i : Fin 32, cellOK (2080+i.val) := by decide +kernel
private theorem block066 : ∀ i : Fin 32, cellOK (2112+i.val) := by decide +kernel
private theorem block067 : ∀ i : Fin 32, cellOK (2144+i.val) := by decide +kernel
private theorem block068 : ∀ i : Fin 32, cellOK (2176+i.val) := by decide +kernel
private theorem block069 : ∀ i : Fin 32, cellOK (2208+i.val) := by decide +kernel
private theorem block070 : ∀ i : Fin 32, cellOK (2240+i.val) := by decide +kernel
private theorem block071 : ∀ i : Fin 32, cellOK (2272+i.val) := by decide +kernel
private theorem block072 : ∀ i : Fin 32, cellOK (2304+i.val) := by decide +kernel
private theorem block073 : ∀ i : Fin 32, cellOK (2336+i.val) := by decide +kernel
private theorem block074 : ∀ i : Fin 32, cellOK (2368+i.val) := by decide +kernel
private theorem block075 : ∀ i : Fin 32, cellOK (2400+i.val) := by decide +kernel
private theorem block076 : ∀ i : Fin 32, cellOK (2432+i.val) := by decide +kernel
private theorem block077 : ∀ i : Fin 32, cellOK (2464+i.val) := by decide +kernel
private theorem block078 : ∀ i : Fin 32, cellOK (2496+i.val) := by decide +kernel
private theorem block079 : ∀ i : Fin 32, cellOK (2528+i.val) := by decide +kernel
private theorem block080 : ∀ i : Fin 32, cellOK (2560+i.val) := by decide +kernel
private theorem block081 : ∀ i : Fin 32, cellOK (2592+i.val) := by decide +kernel
private theorem block082 : ∀ i : Fin 32, cellOK (2624+i.val) := by decide +kernel
private theorem block083 : ∀ i : Fin 32, cellOK (2656+i.val) := by decide +kernel
private theorem block084 : ∀ i : Fin 32, cellOK (2688+i.val) := by decide +kernel
private theorem block085 : ∀ i : Fin 32, cellOK (2720+i.val) := by decide +kernel
private theorem block086 : ∀ i : Fin 32, cellOK (2752+i.val) := by decide +kernel
private theorem block087 : ∀ i : Fin 32, cellOK (2784+i.val) := by decide +kernel
private theorem block088 : ∀ i : Fin 32, cellOK (2816+i.val) := by decide +kernel
private theorem block089 : ∀ i : Fin 32, cellOK (2848+i.val) := by decide +kernel
private theorem block090 : ∀ i : Fin 32, cellOK (2880+i.val) := by decide +kernel
private theorem block091 : ∀ i : Fin 32, cellOK (2912+i.val) := by decide +kernel
private theorem block092 : ∀ i : Fin 32, cellOK (2944+i.val) := by decide +kernel
private theorem block093 : ∀ i : Fin 32, cellOK (2976+i.val) := by decide +kernel
private theorem block094 : ∀ i : Fin 32, cellOK (3008+i.val) := by decide +kernel
private theorem block095 : ∀ i : Fin 32, cellOK (3040+i.val) := by decide +kernel
private theorem block096 : ∀ i : Fin 32, cellOK (3072+i.val) := by decide +kernel
private theorem block097 : ∀ i : Fin 32, cellOK (3104+i.val) := by decide +kernel
private theorem block098 : ∀ i : Fin 32, cellOK (3136+i.val) := by decide +kernel
private theorem block099 : ∀ i : Fin 32, cellOK (3168+i.val) := by decide +kernel
private theorem block100 : ∀ i : Fin 32, cellOK (3200+i.val) := by decide +kernel
private theorem block101 : ∀ i : Fin 32, cellOK (3232+i.val) := by decide +kernel
private theorem block102 : ∀ i : Fin 32, cellOK (3264+i.val) := by decide +kernel
private theorem block103 : ∀ i : Fin 32, cellOK (3296+i.val) := by decide +kernel
private theorem block104 : ∀ i : Fin 32, cellOK (3328+i.val) := by decide +kernel
private theorem block105 : ∀ i : Fin 32, cellOK (3360+i.val) := by decide +kernel
private theorem block106 : ∀ i : Fin 32, cellOK (3392+i.val) := by decide +kernel
private theorem block107 : ∀ i : Fin 32, cellOK (3424+i.val) := by decide +kernel
private theorem block108 : ∀ i : Fin 32, cellOK (3456+i.val) := by decide +kernel
private theorem block109 : ∀ i : Fin 32, cellOK (3488+i.val) := by decide +kernel
private theorem block110 : ∀ i : Fin 32, cellOK (3520+i.val) := by decide +kernel
private theorem block111 : ∀ i : Fin 32, cellOK (3552+i.val) := by decide +kernel
private theorem block112 : ∀ i : Fin 32, cellOK (3584+i.val) := by decide +kernel
private theorem block113 : ∀ i : Fin 32, cellOK (3616+i.val) := by decide +kernel
private theorem block114 : ∀ i : Fin 32, cellOK (3648+i.val) := by decide +kernel
private theorem block115 : ∀ i : Fin 32, cellOK (3680+i.val) := by decide +kernel
private theorem block116 : ∀ i : Fin 32, cellOK (3712+i.val) := by decide +kernel
private theorem block117 : ∀ i : Fin 32, cellOK (3744+i.val) := by decide +kernel
private theorem block118 : ∀ i : Fin 32, cellOK (3776+i.val) := by decide +kernel
private theorem block119 : ∀ i : Fin 32, cellOK (3808+i.val) := by decide +kernel
private theorem block120 : ∀ i : Fin 32, cellOK (3840+i.val) := by decide +kernel
private theorem block121 : ∀ i : Fin 32, cellOK (3872+i.val) := by decide +kernel
private theorem block122 : ∀ i : Fin 32, cellOK (3904+i.val) := by decide +kernel
private theorem block123 : ∀ i : Fin 32, cellOK (3936+i.val) := by decide +kernel
private theorem block124 : ∀ i : Fin 32, cellOK (3968+i.val) := by decide +kernel
private theorem block125 : ∀ i : Fin 32, cellOK (4000+i.val) := by decide +kernel
private theorem block126 : ∀ i : Fin 32, cellOK (4032+i.val) := by decide +kernel
private theorem block127 : ∀ i : Fin 32, cellOK (4064+i.val) := by decide +kernel
private theorem block128 : ∀ i : Fin 32, cellOK (4096+i.val) := by decide +kernel
private theorem block129 : ∀ i : Fin 32, cellOK (4128+i.val) := by decide +kernel
private theorem block130 : ∀ i : Fin 32, cellOK (4160+i.val) := by decide +kernel
private theorem block131 : ∀ i : Fin 32, cellOK (4192+i.val) := by decide +kernel

private theorem allBlocks : ∀ b : Fin 132, ∀ i : Fin 32, cellOK (32*b.val+i.val)
  | ⟨0, _⟩ => block000
  | ⟨1, _⟩ => block001
  | ⟨2, _⟩ => block002
  | ⟨3, _⟩ => block003
  | ⟨4, _⟩ => block004
  | ⟨5, _⟩ => block005
  | ⟨6, _⟩ => block006
  | ⟨7, _⟩ => block007
  | ⟨8, _⟩ => block008
  | ⟨9, _⟩ => block009
  | ⟨10, _⟩ => block010
  | ⟨11, _⟩ => block011
  | ⟨12, _⟩ => block012
  | ⟨13, _⟩ => block013
  | ⟨14, _⟩ => block014
  | ⟨15, _⟩ => block015
  | ⟨16, _⟩ => block016
  | ⟨17, _⟩ => block017
  | ⟨18, _⟩ => block018
  | ⟨19, _⟩ => block019
  | ⟨20, _⟩ => block020
  | ⟨21, _⟩ => block021
  | ⟨22, _⟩ => block022
  | ⟨23, _⟩ => block023
  | ⟨24, _⟩ => block024
  | ⟨25, _⟩ => block025
  | ⟨26, _⟩ => block026
  | ⟨27, _⟩ => block027
  | ⟨28, _⟩ => block028
  | ⟨29, _⟩ => block029
  | ⟨30, _⟩ => block030
  | ⟨31, _⟩ => block031
  | ⟨32, _⟩ => block032
  | ⟨33, _⟩ => block033
  | ⟨34, _⟩ => block034
  | ⟨35, _⟩ => block035
  | ⟨36, _⟩ => block036
  | ⟨37, _⟩ => block037
  | ⟨38, _⟩ => block038
  | ⟨39, _⟩ => block039
  | ⟨40, _⟩ => block040
  | ⟨41, _⟩ => block041
  | ⟨42, _⟩ => block042
  | ⟨43, _⟩ => block043
  | ⟨44, _⟩ => block044
  | ⟨45, _⟩ => block045
  | ⟨46, _⟩ => block046
  | ⟨47, _⟩ => block047
  | ⟨48, _⟩ => block048
  | ⟨49, _⟩ => block049
  | ⟨50, _⟩ => block050
  | ⟨51, _⟩ => block051
  | ⟨52, _⟩ => block052
  | ⟨53, _⟩ => block053
  | ⟨54, _⟩ => block054
  | ⟨55, _⟩ => block055
  | ⟨56, _⟩ => block056
  | ⟨57, _⟩ => block057
  | ⟨58, _⟩ => block058
  | ⟨59, _⟩ => block059
  | ⟨60, _⟩ => block060
  | ⟨61, _⟩ => block061
  | ⟨62, _⟩ => block062
  | ⟨63, _⟩ => block063
  | ⟨64, _⟩ => block064
  | ⟨65, _⟩ => block065
  | ⟨66, _⟩ => block066
  | ⟨67, _⟩ => block067
  | ⟨68, _⟩ => block068
  | ⟨69, _⟩ => block069
  | ⟨70, _⟩ => block070
  | ⟨71, _⟩ => block071
  | ⟨72, _⟩ => block072
  | ⟨73, _⟩ => block073
  | ⟨74, _⟩ => block074
  | ⟨75, _⟩ => block075
  | ⟨76, _⟩ => block076
  | ⟨77, _⟩ => block077
  | ⟨78, _⟩ => block078
  | ⟨79, _⟩ => block079
  | ⟨80, _⟩ => block080
  | ⟨81, _⟩ => block081
  | ⟨82, _⟩ => block082
  | ⟨83, _⟩ => block083
  | ⟨84, _⟩ => block084
  | ⟨85, _⟩ => block085
  | ⟨86, _⟩ => block086
  | ⟨87, _⟩ => block087
  | ⟨88, _⟩ => block088
  | ⟨89, _⟩ => block089
  | ⟨90, _⟩ => block090
  | ⟨91, _⟩ => block091
  | ⟨92, _⟩ => block092
  | ⟨93, _⟩ => block093
  | ⟨94, _⟩ => block094
  | ⟨95, _⟩ => block095
  | ⟨96, _⟩ => block096
  | ⟨97, _⟩ => block097
  | ⟨98, _⟩ => block098
  | ⟨99, _⟩ => block099
  | ⟨100, _⟩ => block100
  | ⟨101, _⟩ => block101
  | ⟨102, _⟩ => block102
  | ⟨103, _⟩ => block103
  | ⟨104, _⟩ => block104
  | ⟨105, _⟩ => block105
  | ⟨106, _⟩ => block106
  | ⟨107, _⟩ => block107
  | ⟨108, _⟩ => block108
  | ⟨109, _⟩ => block109
  | ⟨110, _⟩ => block110
  | ⟨111, _⟩ => block111
  | ⟨112, _⟩ => block112
  | ⟨113, _⟩ => block113
  | ⟨114, _⟩ => block114
  | ⟨115, _⟩ => block115
  | ⟨116, _⟩ => block116
  | ⟨117, _⟩ => block117
  | ⟨118, _⟩ => block118
  | ⟨119, _⟩ => block119
  | ⟨120, _⟩ => block120
  | ⟨121, _⟩ => block121
  | ⟨122, _⟩ => block122
  | ⟨123, _⟩ => block123
  | ⟨124, _⟩ => block124
  | ⟨125, _⟩ => block125
  | ⟨126, _⟩ => block126
  | ⟨127, _⟩ => block127
  | ⟨128, _⟩ => block128
  | ⟨129, _⟩ => block129
  | ⟨130, _⟩ => block130
  | ⟨131, _⟩ => block131
  | ⟨n+132, h⟩ => by omega

private theorem allCells (j : ℕ) (hj : j < 4224) : cellOK j := by
  let b : Fin 132 := ⟨j/32, by omega⟩
  let i : Fin 32 := ⟨j%32, by omega⟩
  have he : 32*b.val+i.val = j := by dsimp [b,i]; omega
  simpa only [he] using allBlocks b i

theorem compact_suffix_step (r : CompactRow) (j : ℕ) (hj : j < 4224) :
    compactHeight r j + compactSuffix r (j+1) ≤ compactSuffix r j := by
  obtain ⟨a,b,c,d,e,_⟩ := allCells j hj
  cases r <;> assumption

theorem compact_first (j : ℕ) (hl : 64 ≤ j) (hr : j < 192) :
    3*100027*64*compactScale ≤ (compactHeight .first j+compactScale)*100000*j :=
  (allCells j (by omega)).2.2.2.2.2.1 hl hr

theorem compact_direct_12 (j : ℕ) (hl : 128 ≤ j) (hr : j < 4224) :
    CompactDirect .first .second 1 1 j :=
  (allCells j hr).2.2.2.2.2.2.1 hl

theorem compact_direct_23 (j : ℕ) (hl : 192 ≤ j) (hr : j < 4224) :
    CompactDirect .second .third 1 1 j :=
  (allCells j hr).2.2.2.2.2.2.2.1 hl

theorem compact_direct_3e (j : ℕ) (hl : 128 ≤ j) (hr : j < 4224) :
    CompactDirect .third .even 1 1 j :=
  (allCells j hr).2.2.2.2.2.2.2.2.1 hl

theorem compact_direct_eo (j : ℕ) (hl : 192 ≤ j) (hr : j < 4224) :
    CompactDirect .even .odd 1 1 j :=
  (allCells j hr).2.2.2.2.2.2.2.2.2.1 hl

theorem compact_direct_oe (j : ℕ) (hl : 128 ≤ j) (hr : j < 4224) :
    CompactDirect .odd .even 267 500 j :=
  (allCells j hr).2.2.2.2.2.2.2.2.2.2.1 hl

theorem compact_short_3 (j : ℕ) (hl : 64 ≤ j) (hr : j < 192) :
    3*100027*64*compactHeight .third 192 ≤ 100000*j*compactHeight .third j :=
  (allCells j (by omega)).2.2.2.2.2.2.2.2.2.2.2.1 hl hr

theorem compact_short_o (j : ℕ) (hl : 64 ≤ j) (hr : j < 192) :
    3*100027*64*compactHeight .odd 192 ≤ 100000*j*compactHeight .odd j :=
  (allCells j (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.1 hl hr

theorem compact_end_check (j : ℕ) (hl : 128 ≤ j) (hr : j < 4224) :
    CompactEndCheck (compactHeight .even j) j :=
  (allCells j hr).2.2.2.2.2.2.2.2.2.2.2.2.2 hl

end LegendreP2.Proofs.G11
