import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.WheelU1To149
import Wheel.ShortSound
import Wheel.S8Grid163Data
namespace ClosedCusp.S8Grid163
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false
open QuotientTable
private def fine1Part0Quotes : List (ℕ×ℕ) := [(0,2),(0,2),(0,3),(0,3),(1,4),(0,4),(1,4),(1,5),(0,5),(0,6),(1,6),(1,6),(3,7),(0,7),(0,8),(1,8),(1,8),(0,9),(0,10),(1,10),(5,10),(0,11),(4,12),(1,12),(1,13),(0,14),(2,14),(3,14),(3,15),(0,16),(0,16),(0,16),(2,17),(5,17),(3,18),(0,19)]
private def fine1Part0Table := absTableU 1 5 fine1Part0Quotes
private theorem fine1Part0Sound : primes.wheel.CapTable fine1Part0Table :=
  certify_fast primes 1 PackShelfU1.book19 PackShelfU1.book149 5 _
    PackShelfU1.registered19 (sound_of_divisor (by decide +kernel) PackShelfU1.registered149)
    (by decide +kernel)
private def fine1Part36Quotes : List (ℕ×ℕ) := [(0,20),(0,20),(0,20),(5,20),(3,21),(5,22),(0,23),(0,24),(1,24),(5,24),(9,24),(3,26),(1,27),(1,27),(1,28),(5,28),(3,29),(5,30),(5,31),(2,32),(0,33),(0,33),(0,34),(1,34),(1,35),(5,35),(7,36),(9,37),(6,39),(2,41),(2,41),(0,42),(1,42),(7,43),(5,43),(0,45)]
private def fine1Part36Table := absTableU 1 81 fine1Part36Quotes
private theorem fine1Part36Sound : primes.wheel.CapTable fine1Part36Table :=
  certify_fast primes 1 PackShelfU1.book19 PackShelfU1.book149 81 _
    PackShelfU1.registered19 (sound_of_divisor (by decide +kernel) PackShelfU1.registered149)
    (by decide +kernel)
private def fine1Part72Quotes : List (ℕ×ℕ) := [(11,46),(10,47),(0,49),(2,49),(0,50),(2,50),(2,51),(0,51),(6,52),(5,52),(3,53),(1,54),(5,55),(9,56),(7,57),(3,58),(3,59),(0,60),(4,61),(5,61),(1,62),(5,62),(5,63),(5,64),(9,65),(3,66),(11,67),(3,69),(7,70),(3,72),(1,72),(0,73),(6,74),(1,74),(1,74),(0,75)]
private def fine1Part72Table := absTableU 1 218 fine1Part72Quotes
private theorem fine1Part72Sound : primes.wheel.CapTable fine1Part72Table :=
  certify_fast primes 1 PackShelfU1.book19 PackShelfU1.book149 218 _
    PackShelfU1.registered19 (sound_of_divisor (by decide +kernel) PackShelfU1.registered149)
    (by decide +kernel)
private def fine1Part108Quotes : List (ℕ×ℕ) := [(1,76),(1,76),(11,77),(11,78),(3,80),(5,81),(5,82),(1,83),(9,84),(1,86),(9,87),(4,88),(2,89),(4,89),(0,90),(3,90),(1,91),(1,92),(7,93),(0,93),(10,94),(1,94),(9,95),(1,97),(5,98),(9,99),(5,100),(5,101),(5,102),(1,103),(5,104),(3,105),(1,106),(9,107),(5,108),(0,109)]
private def fine1Part108Table := absTableU 1 394 fine1Part108Quotes
private theorem fine1Part108Sound : primes.wheel.CapTable fine1Part108Table :=
  certify_fast primes 1 PackShelfU1.book19 PackShelfU1.book149 394 _
    PackShelfU1.registered19 (sound_of_divisor (by decide +kernel) PackShelfU1.registered149)
    (by decide +kernel)
private def fine1Part144Quotes : List (ℕ×ℕ) := [(6,109),(0,110),(1,110),(3,111),(4,112),(2,113),(3,113),(3,114),(3,115),(9,115),(3,116),(7,117),(5,118),(1,119),(5,120),(3,121),(1,122),(9,123),(5,124),(1,125),(5,126),(5,127),(9,128),(5,129),(5,130),(5,131),(5,132),(5,133),(5,134),(1,135),(3,136),(5,136),(4,137),(0,138),(5,138),(0,139)]
private def fine1Part144Table := absTableU 1 586 fine1Part144Quotes
private theorem fine1Part144Sound : primes.wheel.CapTable fine1Part144Table :=
  certify_fast primes 1 PackShelfU1.book19 PackShelfU1.book149 586 _
    PackShelfU1.registered19 (sound_of_divisor (by decide +kernel) PackShelfU1.registered149)
    (by decide +kernel)
private def fine1Part180Quotes : List (ℕ×ℕ) := [(1,140),(5,141),(11,142),(3,143),(7,144),(5,145),(3,146),(5,147),(1,149),(9,150),(9,151),(3,152),(5,153),(3,154),(7,155),(11,156),(3,158),(9,159),(3,160),(9,161),(5,162),(1,164),(3,164),(11,165),(5,166),(1,166),(9,167),(0,169),(8,170),(7,170),(1,171),(3,172),(9,172),(13,174),(3,176),(0,177)]
private def fine1Part180Table := absTableU 1 768 fine1Part180Quotes
private theorem fine1Part180Sound : primes.wheel.CapTable fine1Part180Table :=
  certify_fast primes 1 PackShelfU1.book19 PackShelfU1.book149 768 _
    PackShelfU1.registered19 (sound_of_divisor (by decide +kernel) PackShelfU1.registered149)
    (by decide +kernel)
private def fine1Part216Quotes : List (ℕ×ℕ) := [(1,179),(5,180),(3,181),(1,182),(3,183),(9,184),(13,185),(5,187),(13,188),(9,190),(3,191),(7,192),(17,193),(5,196),(5,197),(7,198),(3,200),(1,201),(11,202),(4,203),(10,205),(13,205),(1,207),(5,207),(3,208),(3,209),(5,210),(1,211),(9,212),(5,213),(1,214),(9,215),(1,216),(5,217),(9,218),(0,219)]
private def fine1Part216Table := absTableU 1 1008 fine1Part216Quotes
private theorem fine1Part216Sound : primes.wheel.CapTable fine1Part216Table :=
  certify_fast primes 1 PackShelfU1.book19 PackShelfU1.book149 1008 _
    PackShelfU1.registered19 (sound_of_divisor (by decide +kernel) PackShelfU1.registered149)
    (by decide +kernel)
private def fine1Part252Quotes : List (ℕ×ℕ) := [(11,220),(11,222),(5,224),(17,225),(1,227),(17,228),(9,231),(7,232),(3,233),(17,234),(1,237),(5,239),(15,240),(5,242),(11,243),(4,245),(0,246),(1,246),(9,247),(13,248),(3,250),(1,251),(5,251),(11,252),(10,255),(4,257),(11,257),(11,259),(1,262),(0,263),(26,264),(4,266),(6,267),(3,273),(5,274),(0,275)]
private def fine1Part252Table := absTableU 1 1254 fine1Part252Quotes
private theorem fine1Part252Sound : primes.wheel.CapTable fine1Part252Table :=
  certify_fast primes 1 PackShelfU1.book19 PackShelfU1.book149 1254 _
    PackShelfU1.registered19 (sound_of_divisor (by decide +kernel) PackShelfU1.registered149)
    (by decide +kernel)
private def fine1Part288Quotes : List (ℕ×ℕ) := [(3,276),(1,277),(3,278),(7,279),(3,280),(5,281),(11,282),(3,283),(3,284),(11,285),(7,286),(5,287),(13,288),(1,289),(19,290),(9,292),(5,294),(17,295),(19,299),(3,301),(11,302),(7,304),(7,305),(5,307),(7,308),(3,310),(7,311),(12,313),(4,314),(3,314),(9,315),(7,317),(3,319),(1,320),(1,321),(0,322)]
private def fine1Part288Table := absTableU 1 1562 fine1Part288Quotes
private theorem fine1Part288Sound : primes.wheel.CapTable fine1Part288Table :=
  certify_fast primes 1 PackShelfU1.book19 PackShelfU1.book149 1562 _
    PackShelfU1.registered19 (sound_of_divisor (by decide +kernel) PackShelfU1.registered149)
    (by decide +kernel)
private def fine1Part324Quotes : List (ℕ×ℕ) := [(12,323),(3,323),(11,324),(5,325),(3,326),(1,327),(3,328),(7,328),(1,329),(3,330),(1,331),(3,332),(19,333),(9,334),(3,335),(7,336),(11,338),(9,339),(3,342),(17,343),(3,345),(7,346),(3,348),(5,349),(13,350),(9,353),(1,354),(13,355),(21,356),(3,359),(9,360),(33,361),(11,365),(21,367),(5,370),(0,371)]
private def fine1Part324Table := absTableU 1 1837 fine1Part324Quotes
private theorem fine1Part324Sound : primes.wheel.CapTable fine1Part324Table :=
  certify_fast primes 1 PackShelfU1.book19 PackShelfU1.book149 1837 _
    PackShelfU1.registered19 (sound_of_divisor (by decide +kernel) PackShelfU1.registered149)
    (by decide +kernel)
private def fine1Part360Quotes : List (ℕ×ℕ) := [(5,373),(13,374),(1,377),(3,377),(3,378),(17,379),(17,380),(4,382),(2,383),(5,383),(7,384),(13,386),(13,387),(5,389),(1,390),(15,390),(5,392),(17,393),(10,397),(4,399),(7,399),(19,400),(5,404),(3,405),(39,406),(13,409),(21,412),(9,417),(7,418),(5,422),(11,423),(3,426),(19,427),(5,428),(3,430),(0,431)]
private def fine1Part360Table := absTableU 1 2172 fine1Part360Quotes
private theorem fine1Part360Sound : primes.wheel.CapTable fine1Part360Table :=
  certify_fast primes 1 PackShelfU1.book19 PackShelfU1.book149 2172 _
    PackShelfU1.registered19 (sound_of_divisor (by decide +kernel) PackShelfU1.registered149)
    (by decide +kernel)
private def fine1Part396Quotes : List (ℕ×ℕ) := [(5,434),(13,435),(11,436),(9,439),(25,442),(13,445),(1,448),(23,449),(9,451),(5,453),(3,454),(3,455),(7,456),(9,457),(9,458),(11,460),(5,461),(5,462),(3,463),(11,464),(11,465),(17,467),(6,469),(8,471),(7,472),(3,473),(5,474),(11,475),(1,477),(5,478),(19,479),(3,480),(9,480),(11,482),(13,484),(0,485)]
private def fine1Part396Table := absTableU 1 2562 fine1Part396Quotes
private theorem fine1Part396Sound : primes.wheel.CapTable fine1Part396Table :=
  certify_fast primes 1 PackShelfU1.book19 PackShelfU1.book149 2562 _
    PackShelfU1.registered19 (sound_of_divisor (by decide +kernel) PackShelfU1.registered149)
    (by decide +kernel)
private def fine1Part432Quotes : List (ℕ×ℕ) := [(17,486),(4,488),(0,489),(13,489),(3,492),(7,493),(21,494),(3,496),(3,498),(9,499),(13,501),(19,504),(13,506),(5,507),(29,508),(1,512),(15,513),(7,515),(5,517),(19,518),(3,522),(9,523),(7,524),(11,528),(15,530),(23,533),(1,535),(27,536),(5,540),(17,541),(13,543),(9,545),(35,547),(7,551),(9,552),(0,555)]
private def fine1Part432Table := absTableU 1 2910 fine1Part432Quotes
private theorem fine1Part432Sound : primes.wheel.CapTable fine1Part432Table :=
  certify_fast primes 1 PackShelfU1.book19 PackShelfU1.book149 2910 _
    PackShelfU1.registered19 (sound_of_divisor (by decide +kernel) PackShelfU1.registered149)
    (by decide +kernel)
private def fine1Part468Quotes : List (ℕ×ℕ) := [(6,556),(39,559),(16,564),(32,567),(1,571),(11,572),(35,574),(17,576),(5,579),(57,581),(2,591),(76,593),(9,601),(0,603)]
private def fine1Part468Table := absTableU 1 3347 fine1Part468Quotes
private theorem fine1Part468Sound : primes.wheel.CapTable fine1Part468Table :=
  certify_fast primes 1 PackShelfU1.book19 PackShelfU1.book149 3347 _
    PackShelfU1.registered19 (sound_of_divisor (by decide +kernel) PackShelfU1.registered149)
    (by decide +kernel)
def caps1 := [fine1Part0Table,fine1Part36Table,fine1Part72Table,fine1Part108Table,fine1Part144Table,fine1Part180Table,fine1Part216Table,fine1Part252Table,fine1Part288Table,fine1Part324Table,fine1Part360Table,fine1Part396Table,fine1Part432Table,fine1Part468Table].flatten
theorem sound1 : primes.wheel.CapTable caps1 := by
  intro p hp
  obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fine1Part0Sound p hp
  · exact fine1Part36Sound p hp
  · exact fine1Part72Sound p hp
  · exact fine1Part108Sound p hp
  · exact fine1Part144Sound p hp
  · exact fine1Part180Sound p hp
  · exact fine1Part216Sound p hp
  · exact fine1Part252Sound p hp
  · exact fine1Part288Sound p hp
  · exact fine1Part324Sound p hp
  · exact fine1Part360Sound p hp
  · exact fine1Part396Sound p hp
  · exact fine1Part432Sound p hp
  · exact fine1Part468Sound p hp
#print axioms sound1
end ClosedCusp.S8Grid163
