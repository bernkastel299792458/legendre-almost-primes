import LegendreP2.Proofs.H27a.RootWeight00To13
import LegendreP2.Proofs.H27a.RootWeight14To17
import LegendreP2.Proofs.H27a.RootWeight18To19
import LegendreP2.Proofs.H27a.RootWeight20To20
import LegendreP2.Proofs.H27a.RootWeight21To21
import LegendreP2.Proofs.H27a.RootWeight22To97

/-! S8 SMOOTH_PROOF, all prime masses for the fine recurrence. -/
namespace LegendreP2.Proofs.H27a
theorem allBucketPrices (pe : LegendreInputs.PrimeEstimates) : ∀ j : Fin 98, BucketBound j (bucketPrice j)
  | ⟨0,_⟩ => bucket00 pe
  | ⟨1,_⟩ => bucket01 pe
  | ⟨2,_⟩ => bucket02 pe
  | ⟨3,_⟩ => bucket03 pe
  | ⟨4,_⟩ => bucket04 pe
  | ⟨5,_⟩ => bucket05 pe
  | ⟨6,_⟩ => bucket06 pe
  | ⟨7,_⟩ => bucket07 pe
  | ⟨8,_⟩ => bucket08 pe
  | ⟨9,_⟩ => bucket09 pe
  | ⟨10,_⟩ => bucket10 pe
  | ⟨11,_⟩ => bucket11 pe
  | ⟨12,_⟩ => bucket12 pe
  | ⟨13,_⟩ => bucket13 pe
  | ⟨14,_⟩ => bucket14 pe
  | ⟨15,_⟩ => bucket15 pe
  | ⟨16,_⟩ => bucket16 pe
  | ⟨17,_⟩ => bucket17 pe
  | ⟨18,_⟩ => bucket18 pe
  | ⟨19,_⟩ => bucket19 pe
  | ⟨20,_⟩ => bucket20 pe
  | ⟨21,_⟩ => bucket21 pe
  | ⟨22,_⟩ => bucket22 pe
  | ⟨23,_⟩ => bucket23 pe
  | ⟨24,_⟩ => bucket24 pe
  | ⟨25,_⟩ => bucket25 pe
  | ⟨26,_⟩ => bucket26 pe
  | ⟨27,_⟩ => bucket27 pe
  | ⟨28,_⟩ => bucket28 pe
  | ⟨29,_⟩ => bucket29 pe
  | ⟨30,_⟩ => bucket30 pe
  | ⟨31,_⟩ => bucket31 pe
  | ⟨32,_⟩ => bucket32 pe
  | ⟨33,_⟩ => bucket33 pe
  | ⟨34,_⟩ => bucket34 pe
  | ⟨35,_⟩ => bucket35 pe
  | ⟨36,_⟩ => bucket36 pe
  | ⟨37,_⟩ => bucket37 pe
  | ⟨38,_⟩ => bucket38 pe
  | ⟨39,_⟩ => bucket39 pe
  | ⟨40,_⟩ => bucket40 pe
  | ⟨41,_⟩ => bucket41 pe
  | ⟨42,_⟩ => bucket42 pe
  | ⟨43,_⟩ => bucket43 pe
  | ⟨44,_⟩ => bucket44 pe
  | ⟨45,_⟩ => bucket45 pe
  | ⟨46,_⟩ => bucket46 pe
  | ⟨47,_⟩ => bucket47 pe
  | ⟨48,_⟩ => bucket48 pe
  | ⟨49,_⟩ => bucket49 pe
  | ⟨50,_⟩ => bucket50 pe
  | ⟨51,_⟩ => bucket51 pe
  | ⟨52,_⟩ => bucket52 pe
  | ⟨53,_⟩ => bucket53 pe
  | ⟨54,_⟩ => bucket54 pe
  | ⟨55,_⟩ => bucket55 pe
  | ⟨56,_⟩ => bucket56 pe
  | ⟨57,_⟩ => bucket57 pe
  | ⟨58,_⟩ => bucket58 pe
  | ⟨59,_⟩ => bucket59 pe
  | ⟨60,_⟩ => bucket60 pe
  | ⟨61,_⟩ => bucket61 pe
  | ⟨62,_⟩ => bucket62 pe
  | ⟨63,_⟩ => bucket63 pe
  | ⟨64,_⟩ => bucket64 pe
  | ⟨65,_⟩ => bucket65 pe
  | ⟨66,_⟩ => bucket66 pe
  | ⟨67,_⟩ => bucket67 pe
  | ⟨68,_⟩ => bucket68 pe
  | ⟨69,_⟩ => bucket69 pe
  | ⟨70,_⟩ => bucket70 pe
  | ⟨71,_⟩ => bucket71 pe
  | ⟨72,_⟩ => bucket72 pe
  | ⟨73,_⟩ => bucket73 pe
  | ⟨74,_⟩ => bucket74 pe
  | ⟨75,_⟩ => bucket75 pe
  | ⟨76,_⟩ => bucket76 pe
  | ⟨77,_⟩ => bucket77 pe
  | ⟨78,_⟩ => bucket78 pe
  | ⟨79,_⟩ => bucket79 pe
  | ⟨80,_⟩ => bucket80 pe
  | ⟨81,_⟩ => bucket81 pe
  | ⟨82,_⟩ => bucket82 pe
  | ⟨83,_⟩ => bucket83 pe
  | ⟨84,_⟩ => bucket84 pe
  | ⟨85,_⟩ => bucket85 pe
  | ⟨86,_⟩ => bucket86 pe
  | ⟨87,_⟩ => bucket87 pe
  | ⟨88,_⟩ => bucket88 pe
  | ⟨89,_⟩ => bucket89 pe
  | ⟨90,_⟩ => bucket90 pe
  | ⟨91,_⟩ => bucket91 pe
  | ⟨92,_⟩ => bucket92 pe
  | ⟨93,_⟩ => bucket93 pe
  | ⟨94,_⟩ => bucket94 pe
  | ⟨95,_⟩ => bucket95 pe
  | ⟨96,_⟩ => bucket96 pe
  | ⟨97,_⟩ => bucket97 pe
  | ⟨j+98,h⟩ => by omega
end LegendreP2.Proofs.H27a
