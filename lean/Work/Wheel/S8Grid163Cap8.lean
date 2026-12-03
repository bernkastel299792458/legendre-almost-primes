import Wheel.Shelves.U4To193
import Wheel.ShortSound
import Wheel.S8Grid163Data
namespace ClosedCusp.S8Grid163
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false
open QuotientTable
private def fine8Part0Quotes : List (ℕ×ℕ) := [(15,1914),(15,1923),(21,1933),(21,1943),(11,1955),(13,1961),(17,1970),(11,1980),(7,1986),(13,1991),(1,2003),(19,2004),(7,2012),(11,2019),(1,2024),(7,2025),(7,2031),(1,2036),(7,2037),(7,2039),(15,2043),(1,2053),(1,2054),(9,2055),(11,2062),(7,2064),(1,2070),(11,2072),(5,2078),(3,2084),(5,2086),(3,2089),(5,2092),(3,2096),(9,2097),(0,2103)]
private def fine8Part0Table := absTableU 4 3138 fine8Part0Quotes
private theorem fine8Part0Sound : primes.wheel.CapTable fine8Part0Table :=
  certify_fast primes 4 ShelfU4.book19 ShelfU4.book193 3138 _
    ShelfU4.registered19 (sound_of_divisor (by decide +kernel) ShelfU4.registered193)
    (by decide +kernel)
private def fine8Part36Quotes : List (ℕ×ℕ) := [(1,2105),(1,2107),(15,2109),(7,2119),(5,2124),(25,2128),(1,2135),(5,2136),(13,2139),(7,2150),(9,2154),(15,2162),(3,2170),(13,2172),(5,2179),(5,2183),(27,2186),(3,2204),(1,2208),(3,2209),(13,2211),(19,2221),(9,2231),(15,2235),(5,2240),(15,2245),(41,2255),(15,2277),(9,2284),(19,2289),(25,2303),(5,2315),(23,2320),(17,2331),(1,2338),(0,2340)]
private def fine8Part36Table := absTableU 4 3484 fine8Part36Quotes
private theorem fine8Part36Sound : primes.wheel.CapTable fine8Part36Table :=
  certify_fast primes 4 ShelfU4.book19 ShelfU4.book193 3484 _
    ShelfU4.registered19 (sound_of_divisor (by decide +kernel) ShelfU4.registered193)
    (by decide +kernel)
private def fine8Part72Quotes : List (ℕ×ℕ) := [(9,2350),(7,2358),(11,2361),(9,2364),(19,2372),(15,2385),(1,2395),(3,2396),(7,2399),(1,2403),(11,2405),(13,2408),(1,2413),(11,2414),(3,2423),(17,2426),(5,2434),(5,2440),(5,2443),(17,2446),(3,2457),(5,2459),(13,2461),(5,2466),(9,2468),(9,2474),(5,2483),(11,2486),(1,2488),(5,2490),(5,2494),(1,2499),(23,2501),(11,2510),(3,2518),(0,2521)]
private def fine8Part72Table := absTableU 4 3930 fine8Part72Quotes
private theorem fine8Part72Sound : primes.wheel.CapTable fine8Part72Table :=
  certify_fast primes 4 ShelfU4.book19 ShelfU4.book193 3930 _
    ShelfU4.registered19 (sound_of_divisor (by decide +kernel) ShelfU4.registered193)
    (by decide +kernel)
private def fine8Part108Quotes : List (ℕ×ℕ) := [(7,2525),(7,2530),(3,2536),(1,2539),(9,2540),(17,2544),(3,2551),(5,2554),(13,2560),(1,2567),(9,2569),(19,2576),(3,2583),(5,2587),(11,2590),(11,2595),(7,2602),(1,2608),(19,2609),(1,2619),(3,2621),(13,2623),(7,2632),(13,2636),(17,2644),(11,2657),(3,2666),(33,2668),(5,2678),(11,2683),(13,2692),(15,2698),(27,2710),(11,2717),(11,2724),(0,2734)]
private def fine8Part108Table := absTableU 4 4252 fine8Part108Quotes
private theorem fine8Part108Sound : primes.wheel.CapTable fine8Part108Table :=
  certify_fast primes 4 ShelfU4.book19 ShelfU4.book193 4252 _
    ShelfU4.registered19 (sound_of_divisor (by decide +kernel) ShelfU4.registered193)
    (by decide +kernel)
private def fine8Part144Quotes : List (ℕ×ℕ) := [(41,2743),(1,2765),(31,2767),(15,2783),(7,2790),(19,2798),(15,2808),(25,2820),(11,2833),(23,2836),(7,2846),(25,2853),(1,2867),(17,2868),(19,2882),(19,2894),(5,2904),(7,2906),(1,2912),(17,2914),(23,2920),(3,2937),(11,2939),(11,2943),(3,2948),(9,2951),(1,2956),(7,2957),(13,2962),(1,2971),(17,2972),(11,2983),(1,2989),(9,2991),(17,2993),(0,3006)]
private def fine8Part144Table := absTableU 4 4644 fine8Part144Quotes
private theorem fine8Part144Sound : primes.wheel.CapTable fine8Part144Table :=
  certify_fast primes 4 ShelfU4.book19 ShelfU4.book193 4644 _
    ShelfU4.registered19 (sound_of_divisor (by decide +kernel) ShelfU4.registered193)
    (by decide +kernel)
private def fine8Part180Quotes : List (ℕ×ℕ) := [(1,3008),(11,3010),(1,3017),(7,3019),(3,3021),(11,3022),(9,3027),(1,3029),(1,3030),(1,3031),(17,3033),(5,3043),(7,3046),(7,3054),(5,3059),(5,3062),(5,3066),(21,3070),(13,3077),(9,3083),(5,3085),(11,3090),(9,3099),(7,3103),(3,3108),(19,3111),(5,3118),(1,3123),(11,3124),(5,3130),(5,3135),(1,3139),(5,3141),(11,3143),(19,3150),(0,3160)]
private def fine8Part180Table := absTableU 4 5124 fine8Part180Quotes
private theorem fine8Part180Sound : primes.wheel.CapTable fine8Part180Table :=
  certify_fast primes 4 ShelfU4.book19 ShelfU4.book193 5124 _
    ShelfU4.registered19 (sound_of_divisor (by decide +kernel) ShelfU4.registered193)
    (by decide +kernel)
private def fine8Part216Quotes : List (ℕ×ℕ) := [(1,3161),(1,3163),(13,3164),(17,3172),(5,3184),(7,3187),(1,3194),(13,3195),(1,3202),(17,3204),(23,3212),(21,3223),(3,3238),(13,3240),(3,3247),(19,3250),(7,3256),(17,3263),(13,3270),(3,3280),(17,3283),(9,3294),(5,3298),(25,3300),(27,3317),(1,3330),(3,3332),(37,3335),(17,3356),(21,3362),(5,3374),(9,3378),(37,3382),(7,3398),(35,3404),(0,3422)]
private def fine8Part216Table := absTableU 4 5418 fine8Part216Quotes
private theorem fine8Part216Sound : primes.wheel.CapTable fine8Part216Table :=
  certify_fast primes 4 ShelfU4.book19 ShelfU4.book193 5418 _
    ShelfU4.registered19 (sound_of_divisor (by decide +kernel) ShelfU4.registered193)
    (by decide +kernel)
private def fine8Part252Quotes : List (ℕ×ℕ) := [(3,3438),(1,3442),(61,3444),(27,3479),(39,3492),(13,3513),(41,3519),(15,3540),(27,3546),(51,3566),(5,3591),(25,3595),(3,3612),(7,3613),(99,3616),(11,3672),(27,3678),(11,3691),(55,3699),(31,3731),(87,3749),(21,3794),(121,3806),(79,3866),(0,3911)]
private def fine8Part252Table := absTableU 4 5940 fine8Part252Quotes
private theorem fine8Part252Sound : primes.wheel.CapTable fine8Part252Table :=
  certify_fast primes 4 ShelfU4.book19 ShelfU4.book193 5940 _
    ShelfU4.registered19 (sound_of_divisor (by decide +kernel) ShelfU4.registered193)
    (by decide +kernel)
def caps8 := [fine8Part0Table,fine8Part36Table,fine8Part72Table,fine8Part108Table,fine8Part144Table,fine8Part180Table,fine8Part216Table,fine8Part252Table].flatten
theorem sound8 : primes.wheel.CapTable caps8 := by
  intro p hp
  obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fine8Part0Sound p hp
  · exact fine8Part36Sound p hp
  · exact fine8Part72Sound p hp
  · exact fine8Part108Sound p hp
  · exact fine8Part144Sound p hp
  · exact fine8Part180Sound p hp
  · exact fine8Part216Sound p hp
  · exact fine8Part252Sound p hp
#print axioms sound8
end ClosedCusp.S8Grid163
