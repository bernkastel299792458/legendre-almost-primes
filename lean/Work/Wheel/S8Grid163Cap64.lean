import Wheel.Shelves.U4To193
import Wheel.ShortSound
import Wheel.S8Grid163Data
namespace ClosedCusp.S8Grid163
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false
open QuotientTable
private def fine64Part0Quotes : List (ℕ×ℕ) := [(111,15755),(79,15834),(63,15887),(63,15940),(63,15967),(127,16007),(95,16043),(111,16110),(143,16169),(47,16233),(47,16259),(31,16286),(47,16312),(31,16337),(111,16351),(111,16377),(111,16444),(15,16485),(111,16498),(79,16566),(15,16617),(79,16632),(207,16685),(127,16735),(111,16789),(31,16841),(31,16865),(111,16893),(47,16949),(79,16975),(79,17030),(79,17069),(15,17093),(159,17106),(111,17188),(0,17242)]
private def fine64Part0Table := absTableU 4 28416 fine64Part0Quotes
private theorem fine64Part0Sound : primes.wheel.CapTable fine64Part0Table :=
  certify_fast primes 4 ShelfU4.book19 ShelfU4.book193 28416 _
    ShelfU4.registered19 (sound_of_divisor (by decide +kernel) ShelfU4.registered193)
    (by decide +kernel)
private def fine64Part36Quotes : List (ℕ×ℕ) := [(79,17283),(95,17337),(63,17386),(15,17388),(31,17401),(47,17428),(95,17454),(31,17495),(63,17521),(31,17574),(79,17587),(15,17628),(95,17642),(143,17689),(143,17757),(111,17827),(31,17889),(63,17915),(95,17942),(47,17994),(159,18021),(111,18074),(15,18141),(63,18152),(127,18165),(287,18198),(15,18357),(79,18370),(287,18436),(95,18544),(95,18582),(143,18647),(63,18741),(127,18753),(191,18846),(0,18926)]
private def fine64Part36Table := absTableU 4 31408 fine64Part36Quotes
private theorem fine64Part36Sound : primes.wheel.CapTable fine64Part36Table :=
  certify_fast primes 4 ShelfU4.book19 ShelfU4.book193 31408 _
    ShelfU4.registered19 (sound_of_divisor (by decide +kernel) ShelfU4.registered193)
    (by decide +kernel)
private def fine64Part72Quotes : List (ℕ×ℕ) := [(271,18962),(47,19095),(47,19132),(319,19145),(31,19266),(127,19293),(15,19360),(15,19374),(111,19385),(111,19450),(79,19529),(79,19582),(15,19635),(111,19648),(15,19675),(127,19687),(31,19719),(191,19745),(31,19836),(15,19862),(31,19875),(47,19901),(31,19929),(15,19944),(95,19958),(111,19984),(63,20027),(15,20079),(95,20090),(31,20141),(31,20156),(111,20169),(111,20195),(15,20272),(143,20286),(0,20350)]
private def fine64Part72Table := absTableU 4 34736 fine64Part72Quotes
private theorem fine64Part72Sound : primes.wheel.CapTable fine64Part72Table :=
  certify_fast primes 4 ShelfU4.book19 ShelfU4.book193 34736 _
    ShelfU4.registered19 (sound_of_divisor (by decide +kernel) ShelfU4.registered193)
    (by decide +kernel)
private def fine64Part108Quotes : List (ℕ×ℕ) := [(63,20405),(31,20433),(31,20459),(79,20486),(63,20512),(15,20548),(15,20562),(47,20576),(95,20602),(15,20642),(63,20655),(47,20695),(79,20733),(79,20761),(63,20799),(111,20853),(79,20869),(15,20882),(63,20891),(95,20904),(31,20984),(191,21010),(63,21089),(47,21130),(79,21171),(31,21198),(15,21225),(47,21238),(63,21265),(15,21291),(63,21305),(79,21332),(47,21371),(15,21410),(143,21424),(0,21450)]
private def fine64Part108Table := absTableU 4 37648 fine64Part108Quotes
private theorem fine64Part108Sound : primes.wheel.CapTable fine64Part108Table :=
  certify_fast primes 4 ShelfU4.book19 ShelfU4.book193 37648 _
    ShelfU4.registered19 (sound_of_divisor (by decide +kernel) ShelfU4.registered193)
    (by decide +kernel)
private def fine64Part144Quotes : List (ℕ×ℕ) := [(15,21503),(31,21513),(111,21529),(63,21594),(15,21621),(15,21633),(95,21647),(31,21673),(111,21700),(15,21766),(127,21780),(95,21847),(47,21886),(15,21900),(31,21913),(191,21939),(79,22005),(111,22057),(31,22122),(31,22135),(127,22161),(15,22217),(239,22231),(63,22333),(111,22371),(95,22408),(367,22462),(47,22612),(15,22625),(319,22638),(15,22808),(207,22821),(143,22909),(31,22991),(415,23017),(0,23213)]
private def fine64Part144Table := absTableU 4 39824 fine64Part144Quotes
private theorem fine64Part144Sound : primes.wheel.CapTable fine64Part144Table :=
  certify_fast primes 4 ShelfU4.book19 ShelfU4.book193 39824 _
    ShelfU4.registered19 (sound_of_divisor (by decide +kernel) ShelfU4.registered193)
    (by decide +kernel)
private def fine64Part180Quotes : List (ℕ×ℕ) := [(207,23239),(191,23358),(127,23487),(223,23530),(127,23612),(15,23692),(47,23706),(111,23734),(63,23787),(79,23840),(191,23878),(175,23956),(255,24050),(15,24143),(31,24155),(111,24182),(79,24232),(143,24284),(95,24361),(95,24414),(79,24467),(63,24520),(31,24549),(111,24558),(95,24614),(63,24666),(111,24680),(95,24758),(31,24799),(95,24826),(111,24880),(79,24892),(15,24945),(127,24958),(143,24996),(0,25091)]
private def fine64Part180Table := absTableU 4 43360 fine64Part180Quotes
private theorem fine64Part180Sound : primes.wheel.CapTable fine64Part180Table :=
  certify_fast primes 4 ShelfU4.book19 ShelfU4.book193 43360 _
    ShelfU4.registered19 (sound_of_divisor (by decide +kernel) ShelfU4.registered193)
    (by decide +kernel)
private def fine64Part216Quotes : List (ℕ×ℕ) := [(175,25117),(31,25180),(15,25206),(79,25221),(127,25244),(15,25299),(31,25312),(95,25340),(79,25391),(31,25456),(15,25483),(143,25496),(31,25524),(95,25538),(15,25592),(223,25604),(143,25681),(47,25747),(31,25771),(207,25796),(47,25874),(127,25915),(95,25956),(47,25994),(63,26034),(79,26059),(191,26088),(47,26198),(143,26236),(207,26301),(15,26392),(95,26406),(95,26460),(79,26524),(127,26563),(0,26604)]
private def fine64Part216Table := absTableU 4 47072 fine64Part216Quotes
private theorem fine64Part216Sound : primes.wheel.CapTable fine64Part216Table :=
  certify_fast primes 4 ShelfU4.book19 ShelfU4.book193 47072 _
    ShelfU4.registered19 (sound_of_divisor (by decide +kernel) ShelfU4.registered193)
    (by decide +kernel)
private def fine64Part252Quotes : List (ℕ×ℕ) := [(191,26619),(47,26728),(143,26754),(79,26819),(111,26885),(143,26939),(15,27006),(31,27018),(271,27046),(191,27138),(143,27254),(15,27307),(335,27320),(95,27494),(159,27560),(79,27664),(127,27678),(303,27758),(255,27859),(79,27990),(127,28017),(495,28094),(47,28336),(159,28350),(95,28401),(239,28481),(319,28598),(303,28714),(15,28880),(367,28895),(175,29026),(159,29145),(383,29227),(399,29392),(15,29600),(0,29613)]
private def fine64Part252Table := absTableU 4 50240 fine64Part252Quotes
private theorem fine64Part252Sound : primes.wheel.CapTable fine64Part252Table :=
  certify_fast primes 4 ShelfU4.book19 ShelfU4.book193 50240 _
    ShelfU4.registered19 (sound_of_divisor (by decide +kernel) ShelfU4.registered193)
    (by decide +kernel)
private def fine64Part288Quotes : List (ℕ×ℕ) := [(351,29690),(271,29851),(79,29987),(127,30027),(751,30120),(255,30471),(191,30607),(447,30632),(143,30870),(687,30937),(463,31274),(927,31490),(383,31927),(1407,32098),(511,32805),(0,33045)]
private def fine64Part288Table := absTableU 4 56496 fine64Part288Quotes
private theorem fine64Part288Sound : primes.wheel.CapTable fine64Part288Table :=
  certify_fast primes 4 ShelfU4.book19 ShelfU4.book193 56496 _
    ShelfU4.registered19 (sound_of_divisor (by decide +kernel) ShelfU4.registered193)
    (by decide +kernel)
def caps64 := [fine64Part0Table,fine64Part36Table,fine64Part72Table,fine64Part108Table,fine64Part144Table,fine64Part180Table,fine64Part216Table,fine64Part252Table,fine64Part288Table].flatten
theorem sound64 : primes.wheel.CapTable caps64 := by
  intro p hp
  obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fine64Part0Sound p hp
  · exact fine64Part36Sound p hp
  · exact fine64Part72Sound p hp
  · exact fine64Part108Sound p hp
  · exact fine64Part144Sound p hp
  · exact fine64Part180Sound p hp
  · exact fine64Part216Sound p hp
  · exact fine64Part252Sound p hp
  · exact fine64Part288Sound p hp
#print axioms sound64
end ClosedCusp.S8Grid163
