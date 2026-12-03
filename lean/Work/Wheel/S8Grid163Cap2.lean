import Wheel.Shelves.U2To193
import Wheel.ShortSound
import Wheel.S8Grid163Data
namespace ClosedCusp.S8Grid163
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false
open QuotientTable
private def fine2Part0Quotes : List (ℕ×ℕ) := [(6,555),(5,559),(8,561),(9,563),(2,566),(2,567),(2,568),(4,569),(3,570),(4,572),(2,573),(18,575),(4,576),(2,578),(4,580),(2,582),(6,583),(5,586),(5,587),(15,588),(13,592),(0,596),(4,597),(2,599),(3,600),(4,601),(6,603),(9,606),(1,608),(2,609),(9,610),(2,612),(3,613),(17,614),(0,618),(0,619)]
private def fine2Part0Table := absTableU 2 1673 fine2Part0Quotes
private theorem fine2Part0Sound : primes.wheel.CapTable fine2Part0Table :=
  certify_fast primes 2 ShelfU2.book19 ShelfU2.book193 1673 _
    ShelfU2.registered19 (sound_of_divisor (by decide +kernel) ShelfU2.registered193)
    (by decide +kernel)
private def fine2Part36Quotes : List (ℕ×ℕ) := [(11,621),(21,625),(6,629),(0,630),(23,631),(1,640),(10,641),(7,644),(13,646),(0,649),(13,650),(9,657),(4,660),(0,661),(14,662),(1,668),(12,669),(16,672),(4,675),(7,676),(1,680),(11,681),(11,682),(14,686),(12,691),(7,693),(2,694),(3,696),(7,697),(6,699),(1,703),(8,704),(9,708),(1,711),(4,712),(0,713)]
private def fine2Part36Table := absTableU 2 1894 fine2Part36Quotes
private theorem fine2Part36Sound : primes.wheel.CapTable fine2Part36Table :=
  certify_fast primes 2 ShelfU2.book19 ShelfU2.book193 1894 _
    ShelfU2.registered19 (sound_of_divisor (by decide +kernel) ShelfU2.registered193)
    (by decide +kernel)
private def fine2Part72Quotes : List (ℕ×ℕ) := [(1,715),(4,716),(7,717),(4,721),(2,722),(2,724),(2,725),(5,726),(5,727),(0,728),(1,729),(1,730),(3,731),(11,733),(5,734),(8,736),(1,737),(4,738),(1,739),(10,741),(6,742),(5,743),(6,747),(19,752),(11,756),(8,758),(2,762),(18,763),(1,769),(12,771),(1,776),(12,777),(4,779),(1,781),(24,782),(0,787)]
private def fine2Part72Table := absTableU 2 2206 fine2Part72Quotes
private theorem fine2Part72Sound : primes.wheel.CapTable fine2Part72Table :=
  certify_fast primes 2 ShelfU2.book19 ShelfU2.book193 2206 _
    ShelfU2.registered19 (sound_of_divisor (by decide +kernel) ShelfU2.registered193)
    (by decide +kernel)
private def fine2Part108Quotes : List (ℕ×ℕ) := [(15,789),(13,793),(7,797),(13,800),(3,805),(21,807),(13,812),(16,815),(3,820),(5,822),(18,825),(7,827),(14,832),(7,835),(5,838),(3,839),(5,840),(8,842),(8,846),(2,850),(5,851),(9,852),(1,854),(7,855),(5,857),(8,860),(0,861),(20,862),(2,866),(2,867),(5,868),(2,870),(10,872),(0,873),(1,874),(0,875)]
private def fine2Part108Table := absTableU 2 2450 fine2Part108Quotes
private theorem fine2Part108Sound : primes.wheel.CapTable fine2Part108Table :=
  certify_fast primes 2 ShelfU2.book19 ShelfU2.book193 2450 _
    ShelfU2.registered19 (sound_of_divisor (by decide +kernel) ShelfU2.registered193)
    (by decide +kernel)
private def fine2Part144Quotes : List (ℕ×ℕ) := [(0,877),(24,878),(3,884),(3,885),(10,887),(11,890),(2,893),(8,894),(5,896),(18,898),(2,904),(0,905),(16,906),(2,912),(15,915),(4,919),(12,921),(3,923),(5,924),(26,925),(0,933),(13,934),(5,935),(9,938),(11,943),(14,945),(13,952),(2,955),(14,956),(2,959),(42,961),(1,971),(2,972),(3,974),(42,975),(0,986)]
private def fine2Part144Table := absTableU 2 2766 fine2Part144Quotes
private theorem fine2Part144Sound : primes.wheel.CapTable fine2Part144Table :=
  certify_fast primes 2 ShelfU2.book19 ShelfU2.book193 2766 _
    ShelfU2.registered19 (sound_of_divisor (by decide +kernel) ShelfU2.registered193)
    (by decide +kernel)
private def fine2Part180Quotes : List (ℕ×ℕ) := [(3,990),(27,992),(7,998),(36,1002),(7,1010),(13,1014),(18,1018),(28,1026),(6,1034),(1,1036),(9,1038),(52,1040),(0,1056),(20,1057),(40,1064),(8,1076),(39,1080),(25,1089),(66,1096),(0,1115)]
private def fine2Part180Table := absTableU 2 3156 fine2Part180Quotes
private theorem fine2Part180Sound : primes.wheel.CapTable fine2Part180Table :=
  certify_fast primes 2 ShelfU2.book19 ShelfU2.book193 3156 _
    ShelfU2.registered19 (sound_of_divisor (by decide +kernel) ShelfU2.registered193)
    (by decide +kernel)
def caps2 := [fine2Part0Table,fine2Part36Table,fine2Part72Table,fine2Part108Table,fine2Part144Table,fine2Part180Table].flatten
theorem sound2 : primes.wheel.CapTable caps2 := by
  intro p hp
  obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fine2Part0Sound p hp
  · exact fine2Part36Sound p hp
  · exact fine2Part72Sound p hp
  · exact fine2Part108Sound p hp
  · exact fine2Part144Sound p hp
  · exact fine2Part180Sound p hp
#print axioms sound2
end ClosedCusp.S8Grid163
