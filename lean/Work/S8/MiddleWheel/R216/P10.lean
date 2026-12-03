import S8.MiddleWheel.R216.Basis
import SmoothPrices.S8CapAppend
namespace ClosedCusp.SmallWheel216
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window216To217Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2080 := priorityStep (252294666666666666666667/288000000000000000000000) (87526953333333333333333449/99840000000000000000000000) 1182315368793000000 220446000000 740642972000000
private def c2080g0Quotes : List (ℕ×ℕ) := [(18,2716),(11,2722),(4,2727),(6,2729),(5,2732),(9,2735),(7,2739),(3,2740),(1,2742),(9,2743),(4,2744),(14,2745),(2,2746),(2,2748),(2,2749),(0,2750)]
private def c2080g0 := absTableU 2 9422 c2080g0Quotes
private theorem c2080g0OK : p73.wheel.CapTable c2080g0 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9422 c2080g0Quotes (by decide +kernel)
private def c2080g1Quotes : List (ℕ×ℕ) := [(22,2751),(0,2755),(1,2756),(0,2757),(7,2758),(8,2759),(9,2760),(1,2763),(2,2764),(11,2765),(2,2769),(0,2770),(1,2771),(2,2772),(9,2773),(0,2775)]
private def c2080g1 := absTableU 2 9538 c2080g1Quotes
private theorem c2080g1OK : p73.wheel.CapTable c2080g1 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9538 c2080g1Quotes (by decide +kernel)
private def c2080g2Quotes : List (ℕ×ℕ) := [(13,2776),(0,2777),(5,2778),(7,2780),(0,2781),(1,2782),(6,2783),(10,2784),(2,2786),(5,2787),(9,2788),(1,2790),(2,2791),(14,2792),(0,2796),(0,2797)]
private def c2080g2 := absTableU 2 9634 c2080g2Quotes
private theorem c2080g2OK : p73.wheel.CapTable c2080g2 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9634 c2080g2Quotes (by decide +kernel)
private def c2080g3Quotes : List (ℕ×ℕ) := [(11,2798),(6,2800),(1,2801),(2,2802),(2,2803),(2,2804),(2,2805),(9,2806),(1,2809),(8,2810),(7,2811),(1,2812),(2,2813),(1,2814),(0,2815),(0,2816)]
private def c2080g3 := absTableU 2 9726 c2080g3Quotes
private theorem c2080g3OK : p73.wheel.CapTable c2080g3 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9726 c2080g3Quotes (by decide +kernel)
private def c2080g4Quotes : List (ℕ×ℕ) := [(0,2818),(2,2819),(18,2820),(4,2823),(1,2825),(3,2826),(9,2827),(3,2829),(0,2830),(14,2831),(1,2834),(0,2835),(11,2836),(8,2837),(4,2839),(0,2840)]
private def c2080g4 := absTableU 2 9807 c2080g4Quotes
private theorem c2080g4OK : p73.wheel.CapTable c2080g4 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9807 c2080g4Quotes (by decide +kernel)
private def c2080g5Quotes : List (ℕ×ℕ) := [(0,2844),(1,2845),(6,2846),(2,2847),(2,2848),(8,2849),(5,2852),(2,2854),(1,2855),(1,2857),(9,2858),(0,2860),(6,2861),(29,2863),(1,2866),(0,2867)]
private def c2080g5 := absTableU 2 9912 c2080g5Quotes
private theorem c2080g5OK : p73.wheel.CapTable c2080g5 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9912 c2080g5Quotes (by decide +kernel)
private def c2080g6Quotes : List (ℕ×ℕ) := [(15,2868),(2,2871),(1,2873),(6,2874),(1,2877),(0,2878),(1,2879),(5,2880),(11,2883),(26,2884),(0,2890),(4,2891),(1,2894),(1,2895),(4,2896),(0,2897)]
private def c2080g6 := absTableU 2 10002 c2080g6Quotes
private theorem c2080g6OK : p73.wheel.CapTable c2080g6 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10002 c2080g6Quotes (by decide +kernel)
private def c2080g7Quotes : List (ℕ×ℕ) := [(1,2898),(4,2900),(4,2903),(6,2905),(2,2907),(2,2908),(6,2909),(7,2910),(11,2913),(2,2915),(4,2917),(3,2918),(5,2919),(7,2922),(4,2923),(0,2925)]
private def c2080g7 := absTableU 2 10103 c2080g7Quotes
private theorem c2080g7OK : p73.wheel.CapTable c2080g7 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10103 c2080g7Quotes (by decide +kernel)
private def c2080g8Quotes : List (ℕ×ℕ) := [(8,2928),(5,2929),(2,2931),(15,2932),(10,2935),(2,2937),(4,2938),(1,2939),(17,2940),(4,2944),(14,2946),(15,2948),(7,2952),(2,2954),(28,2955),(0,2959)]
private def c2080g8 := absTableU 2 10197 c2080g8Quotes
private theorem c2080g8OK : p73.wheel.CapTable c2080g8 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10197 c2080g8Quotes (by decide +kernel)
private def c2080g9Quotes : List (ℕ×ℕ) := [(11,2961),(2,2963),(22,2965),(7,2973),(8,2974),(19,2979),(7,2984),(1,2988),(27,2989),(7,2993),(29,2994),(49,3006),(0,3015)]
private def c2080g9 := absTableU 2 10350 c2080g9Quotes
private theorem c2080g9OK : p73.wheel.CapTable c2080g9 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10350 c2080g9Quotes (by decide +kernel)
def box2080 := (((c2080g0 ++ c2080g1) ++ (c2080g2 ++ (c2080g3 ++ c2080g4))) ++ ((c2080g5 ++ c2080g6) ++ (c2080g7 ++ (c2080g8 ++ c2080g9))))
theorem paid2080 : PrimeHeightJob row job step2080 :=
  RowWheel.cap_paid (domain:=p73.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2080g0OK c2080g1OK) (PhysicalCap.append c2080g2OK (PhysicalCap.append c2080g3OK c2080g4OK))) (PhysicalCap.append (PhysicalCap.append c2080g5OK c2080g6OK) (PhysicalCap.append c2080g7OK (PhysicalCap.append c2080g8OK c2080g9OK)))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2080 rfl (by decide +kernel) (by decide +kernel)
def step2082 := priorityStep (87526953333333333333333449/99840000000000000000000000) (131387633333333333333333507/149760000000000000000000000) 1177352814719000000 219957000000 740094826000000
private def c2082g0Quotes : List (ℕ×ℕ) := [(30,2537),(6,2543),(7,2545),(9,2549),(5,2553),(4,2555),(7,2556),(3,2560),(7,2562),(14,2563),(2,2564),(1,2565),(8,2566),(3,2568),(18,2572),(0,2574)]
private def c2082g0 := absTableU 2 8749 c2082g0Quotes
private theorem c2082g0OK : p73.wheel.CapTable c2082g0 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 8749 c2082g0Quotes (by decide +kernel)
private def c2082g1Quotes : List (ℕ×ℕ) := [(12,2575),(12,2577),(4,2581),(16,2582),(1,2585),(2,2586),(4,2587),(1,2588),(4,2589),(9,2591),(10,2593),(16,2595),(6,2597),(0,2599),(1,2600),(0,2601)]
private def c2082g1 := absTableU 2 8890 c2082g1Quotes
private theorem c2082g1OK : p73.wheel.CapTable c2082g1 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 8890 c2082g1Quotes (by decide +kernel)
private def c2082g2Quotes : List (ℕ×ℕ) := [(0,2605),(12,2606),(11,2610),(2,2612),(3,2613),(3,2615),(2,2617),(1,2618),(3,2619),(3,2620),(5,2622),(2,2623),(1,2625),(6,2626),(1,2627),(0,2628)]
private def c2082g2 := absTableU 2 9020 c2082g2Quotes
private theorem c2082g2OK : p73.wheel.CapTable c2082g2 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9020 c2082g2Quotes (by decide +kernel)
private def c2082g3Quotes : List (ℕ×ℕ) := [(1,2629),(1,2630),(2,2631),(1,2632),(5,2633),(1,2635),(10,2636),(1,2637),(17,2638),(0,2639),(0,2640),(4,2641),(4,2642),(2,2643),(11,2644),(0,2645)]
private def c2082g3 := absTableU 2 9093 c2082g3Quotes
private theorem c2082g3OK : p73.wheel.CapTable c2082g3 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9093 c2082g3Quotes (by decide +kernel)
private def c2082g4Quotes : List (ℕ×ℕ) := [(1,2646),(3,2647),(2,2649),(3,2650),(3,2651),(6,2652),(1,2654),(12,2655),(2,2657),(1,2658),(1,2660),(13,2661),(11,2665),(11,2667),(1,2669),(0,2670)]
private def c2082g4 := absTableU 2 9169 c2082g4Quotes
private theorem c2082g4OK : p73.wheel.CapTable c2082g4 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9169 c2082g4Quotes (by decide +kernel)
private def c2082g5Quotes : List (ℕ×ℕ) := [(7,2671),(3,2674),(4,2676),(0,2677),(3,2678),(1,2680),(4,2681),(0,2682),(1,2683),(11,2684),(2,2686),(3,2688),(2,2689),(1,2690),(5,2691),(0,2694)]
private def c2082g5 := absTableU 2 9256 c2082g5Quotes
private theorem c2082g5OK : p73.wheel.CapTable c2082g5 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9256 c2082g5Quotes (by decide +kernel)
private def c2082g6Quotes : List (ℕ×ℕ) := [(7,2695),(2,2696),(8,2697),(5,2699),(1,2700),(9,2701),(2,2702),(2,2703),(5,2704),(18,2705),(8,2708),(1,2709),(0,2710),(1,2711),(1,2712),(0,2713)]
private def c2082g6 := absTableU 2 9325 c2082g6Quotes
private theorem c2082g6OK : p73.wheel.CapTable c2082g6 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9325 c2082g6Quotes (by decide +kernel)
private def c2082g7Quotes : List (ℕ×ℕ) := [(6,2715),(13,2716),(9,2719),(3,2724),(2,2725),(6,2727),(2,2730),(2,2731),(3,2733),(0,2734),(9,2735),(7,2739),(2,2740),(2,2741),(9,2743),(0,2744)]
private def c2082g7 := absTableU 2 9415 c2082g7Quotes
private theorem c2082g7OK : p73.wheel.CapTable c2082g7 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9415 c2082g7Quotes (by decide +kernel)
private def c2082g8Quotes : List (ℕ×ℕ) := [(0,2746),(1,2747),(5,2748),(14,2750),(2,2752),(11,2753),(20,2757),(0,2761),(5,2762),(1,2763),(7,2764),(6,2767),(2,2769),(14,2770),(6,2774),(0,2776)]
private def c2082g8 := absTableU 2 9525 c2082g8Quotes
private theorem c2082g8OK : p73.wheel.CapTable c2082g8 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9525 c2082g8Quotes (by decide +kernel)
private def c2082g9Quotes : List (ℕ×ℕ) := [(3,2778),(9,2779),(7,2781),(12,2784),(18,2786),(20,2790),(5,2797),(21,2799),(18,2804),(33,2810),(0,2818)]
private def c2082g9 := absTableU 2 9649 c2082g9Quotes
private theorem c2082g9OK : p73.wheel.CapTable c2082g9 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9649 c2082g9Quotes (by decide +kernel)
def box2082 := (((c2082g0 ++ c2082g1) ++ (c2082g2 ++ (c2082g3 ++ c2082g4))) ++ ((c2082g5 ++ c2082g6) ++ (c2082g7 ++ (c2082g8 ++ c2082g9))))
theorem paid2082 : PrimeHeightJob row job step2082 :=
  RowWheel.cap_paid (domain:=p73.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2082g0OK c2082g1OK) (PhysicalCap.append c2082g2OK (PhysicalCap.append c2082g3OK c2082g4OK))) (PhysicalCap.append (PhysicalCap.append c2082g5OK c2082g6OK) (PhysicalCap.append c2082g7OK (PhysicalCap.append c2082g8OK c2082g9OK)))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2082 rfl (by decide +kernel) (by decide +kernel)
def step2084 := priorityStep (131387633333333333333333507/149760000000000000000000000) (262969673333333333333333681/299520000000000000000000000) 1175042764170000000 219469000000 739547491000000
private def c2084g0Quotes : List (ℕ×ℕ) := [(29,2375),(1,2381),(10,2382),(17,2387),(3,2390),(1,2392),(20,2393),(1,2398),(0,2399),(0,2400),(7,2401),(3,2404),(10,2405),(1,2407),(2,2408),(0,2409)]
private def c2084g0 := absTableU 2 8133 c2084g0Quotes
private theorem c2084g0OK : p67.wheel.CapTable c2084g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 8133 c2084g0Quotes (by decide +kernel)
private def c2084g1Quotes : List (ℕ×ℕ) := [(25,2410),(1,2413),(2,2414),(4,2415),(1,2416),(9,2417),(4,2422),(2,2424),(8,2426),(5,2428),(4,2429),(5,2431),(2,2433),(3,2434),(13,2435),(0,2436)]
private def c2084g1 := absTableU 2 8255 c2084g1Quotes
private theorem c2084g1OK : p67.wheel.CapTable c2084g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 8255 c2084g1Quotes (by decide +kernel)
private def c2084g2Quotes : List (ℕ×ℕ) := [(1,2437),(5,2438),(3,2439),(1,2441),(9,2442),(2,2444),(1,2445),(8,2446),(2,2447),(3,2449),(4,2450),(0,2451),(4,2452),(3,2453),(1,2454),(0,2455)]
private def c2084g2 := absTableU 2 8365 c2084g2Quotes
private theorem c2084g2OK : p67.wheel.CapTable c2084g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 8365 c2084g2Quotes (by decide +kernel)
private def c2084g3Quotes : List (ℕ×ℕ) := [(0,2456),(7,2457),(7,2458),(3,2460),(6,2461),(4,2463),(2,2464),(5,2465),(0,2466),(2,2467),(1,2468),(2,2469),(2,2471),(0,2472),(7,2473),(0,2474)]
private def c2084g3 := absTableU 2 8430 c2084g3Quotes
private theorem c2084g3OK : p67.wheel.CapTable c2084g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 8430 c2084g3Quotes (by decide +kernel)
private def c2084g4Quotes : List (ℕ×ℕ) := [(3,2475),(7,2476),(4,2477),(8,2478),(0,2479),(1,2480),(14,2481),(7,2482),(0,2483),(2,2484),(2,2486),(6,2487),(1,2488),(2,2489),(5,2490),(0,2491)]
private def c2084g4 := absTableU 2 8494 c2084g4Quotes
private theorem c2084g4OK : p67.wheel.CapTable c2084g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 8494 c2084g4Quotes (by decide +kernel)
private def c2084g5Quotes : List (ℕ×ℕ) := [(5,2493),(13,2494),(20,2495),(3,2499),(2,2500),(3,2502),(2,2503),(2,2504),(1,2505),(2,2506),(1,2507),(0,2508),(21,2509),(3,2516),(7,2518),(0,2519)]
private def c2084g5 := absTableU 2 8575 c2084g5Quotes
private theorem c2084g5OK : p67.wheel.CapTable c2084g5 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 8575 c2084g5Quotes (by decide +kernel)
private def c2084g6Quotes : List (ℕ×ℕ) := [(2,2521),(0,2522),(1,2523),(1,2524),(9,2525),(2,2527),(2,2528),(8,2529),(14,2532),(2,2535),(6,2537),(5,2538),(2,2540),(1,2541),(11,2542),(0,2545)]
private def c2084g6 := absTableU 2 8682 c2084g6Quotes
private theorem c2084g6OK : p67.wheel.CapTable c2084g6 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 8682 c2084g6Quotes (by decide +kernel)
private def c2084g7Quotes : List (ℕ×ℕ) := [(2,2546),(12,2547),(1,2548),(4,2549),(2,2550),(0,2551),(1,2552),(1,2553),(2,2554),(3,2555),(13,2557),(2,2560),(3,2561),(0,2563),(3,2564),(0,2566)]
private def c2084g7 := absTableU 2 8764 c2084g7Quotes
private theorem c2084g7OK : p67.wheel.CapTable c2084g7 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 8764 c2084g7Quotes (by decide +kernel)
private def c2084g8Quotes : List (ℕ×ℕ) := [(17,2567),(10,2569),(0,2572),(1,2574),(0,2575),(1,2576),(31,2577),(12,2581),(4,2585),(4,2586),(8,2587),(2,2588),(4,2589),(39,2591),(13,2600),(0,2603)]
private def c2084g8 := absTableU 2 8836 c2084g8Quotes
private theorem c2084g8OK : p67.wheel.CapTable c2084g8 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 8836 c2084g8Quotes (by decide +kernel)
private def c2084g9Quotes : List (ℕ×ℕ) := [(4,2607),(46,2609),(3,2624),(46,2625),(0,2642)]
private def c2084g9 := absTableU 2 9010 c2084g9Quotes
private theorem c2084g9OK : p67.wheel.CapTable c2084g9 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 9010 c2084g9Quotes (by decide +kernel)
def box2084 := (((c2084g0 ++ c2084g1) ++ (c2084g2 ++ (c2084g3 ++ c2084g4))) ++ ((c2084g5 ++ c2084g6) ++ (c2084g7 ++ (c2084g8 ++ c2084g9))))
theorem paid2084 : PrimeHeightJob row job step2084 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2084g0OK c2084g1OK) (PhysicalCap.append c2084g2OK (PhysicalCap.append c2084g3OK c2084g4OK))) (PhysicalCap.append (PhysicalCap.append c2084g5OK c2084g6OK) (PhysicalCap.append c2084g7OK (PhysicalCap.append c2084g8OK c2084g9OK)))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2084 rfl (by decide +kernel) (by decide +kernel)
def step2086 := priorityStep (262969673333333333333333681/299520000000000000000000000) (7310113333333333333333343/8320000000000000000000000) 1169886577172000000 218983000000 739000965000000
private def c2086g0Quotes : List (ℕ×ℕ) := [(22,2219),(23,2224),(2,2229),(0,2230),(15,2231),(7,2235),(2,2237),(1,2238),(1,2239),(6,2240),(18,2242),(1,2245),(0,2246),(1,2247),(1,2248),(0,2249)]
private def c2086g0 := absTableU 2 7558 c2086g0Quotes
private theorem c2086g0OK : p67.wheel.CapTable c2086g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7558 c2086g0Quotes (by decide +kernel)
private def c2086g1Quotes : List (ℕ×ℕ) := [(10,2251),(3,2253),(2,2254),(3,2255),(0,2256),(1,2257),(6,2258),(2,2260),(8,2262),(2,2263),(0,2264),(1,2266),(1,2267),(3,2268),(7,2269),(0,2270)]
private def c2086g1 := absTableU 2 7681 c2086g1Quotes
private theorem c2086g1OK : p67.wheel.CapTable c2086g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7681 c2086g1Quotes (by decide +kernel)
private def c2086g2Quotes : List (ℕ×ℕ) := [(2,2271),(1,2272),(2,2273),(3,2274),(0,2275),(2,2276),(1,2277),(1,2278),(4,2279),(11,2281),(1,2282),(7,2283),(2,2284),(6,2285),(0,2287),(0,2288)]
private def c2086g2 := absTableU 2 7758 c2086g2Quotes
private theorem c2086g2OK : p67.wheel.CapTable c2086g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7758 c2086g2Quotes (by decide +kernel)
private def c2086g3Quotes : List (ℕ×ℕ) := [(17,2289),(1,2291),(1,2292),(1,2293),(2,2294),(0,2295),(1,2296),(6,2297),(1,2298),(2,2299),(0,2300),(1,2301),(14,2302),(0,2303),(1,2304),(0,2305)]
private def c2086g3 := absTableU 2 7818 c2086g3Quotes
private theorem c2086g3OK : p67.wheel.CapTable c2086g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7818 c2086g3Quotes (by decide +kernel)
private def c2086g4Quotes : List (ℕ×ℕ) := [(0,2306),(2,2307),(2,2308),(1,2309),(1,2310),(1,2312),(1,2313),(10,2314),(1,2315),(5,2316),(2,2317),(1,2318),(5,2319),(2,2320),(4,2321),(0,2323)]
private def c2086g4 := absTableU 2 7887 c2086g4Quotes
private theorem c2086g4OK : p67.wheel.CapTable c2086g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7887 c2086g4Quotes (by decide +kernel)
private def c2086g5Quotes : List (ℕ×ℕ) := [(1,2325),(10,2327),(6,2329),(15,2331),(1,2332),(2,2333),(1,2334),(1,2335),(2,2336),(7,2337),(5,2338),(2,2339),(0,2340),(4,2341),(2,2343),(0,2344)]
private def c2086g5 := absTableU 2 7945 c2086g5Quotes
private theorem c2086g5OK : p67.wheel.CapTable c2086g5 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7945 c2086g5Quotes (by decide +kernel)
private def c2086g6Quotes : List (ℕ×ℕ) := [(1,2345),(5,2346),(4,2348),(1,2349),(7,2351),(6,2352),(4,2353),(6,2354),(1,2355),(2,2356),(1,2357),(1,2358),(14,2359),(3,2362),(4,2363),(0,2365)]
private def c2086g6 := absTableU 2 8023 c2086g6Quotes
private theorem c2086g6OK : p67.wheel.CapTable c2086g6 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 8023 c2086g6Quotes (by decide +kernel)
private def c2086g7Quotes : List (ℕ×ℕ) := [(4,2367),(16,2368),(1,2370),(4,2371),(0,2372),(1,2374),(1,2375),(12,2376),(6,2377),(1,2378),(0,2379),(4,2380),(1,2381),(3,2382),(0,2384),(0,2385)]
private def c2086g7 := absTableU 2 8101 c2086g7Quotes
private theorem c2086g7OK : p67.wheel.CapTable c2086g7 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 8101 c2086g7Quotes (by decide +kernel)
private def c2086g8Quotes : List (ℕ×ℕ) := [(3,2386),(9,2387),(13,2389),(5,2393),(13,2395),(0,2397),(1,2398),(3,2399),(4,2402),(0,2403),(5,2404),(3,2406),(6,2407),(2,2408),(4,2409),(0,2411)]
private def c2086g8 := absTableU 2 8172 c2086g8Quotes
private theorem c2086g8OK : p67.wheel.CapTable c2086g8 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 8172 c2086g8Quotes (by decide +kernel)
private def c2086g9Quotes : List (ℕ×ℕ) := [(5,2412),(9,2413),(11,2416),(1,2422),(4,2423),(6,2425),(11,2427),(1,2430),(12,2431),(13,2435),(8,2436),(15,2438),(8,2443),(8,2445),(14,2447),(0,2452)]
private def c2086g9 := absTableU 2 8275 c2086g9Quotes
private theorem c2086g9OK : p67.wheel.CapTable c2086g9 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 8275 c2086g9Quotes (by decide +kernel)
private def c2086g10Quotes : List (ℕ×ℕ) := [(17,2454),(26,2459),(0,2466)]
private def c2086g10 := absTableU 2 8424 c2086g10Quotes
private theorem c2086g10OK : p67.wheel.CapTable c2086g10 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 8424 c2086g10Quotes (by decide +kernel)
def box2086 := (((c2086g0 ++ c2086g1) ++ (c2086g2 ++ (c2086g3 ++ c2086g4))) ++ ((c2086g5 ++ (c2086g6 ++ c2086g7)) ++ (c2086g8 ++ (c2086g9 ++ c2086g10))))
theorem paid2086 : PrimeHeightJob row job step2086 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2086g0OK c2086g1OK) (PhysicalCap.append c2086g2OK (PhysicalCap.append c2086g3OK c2086g4OK))) (PhysicalCap.append (PhysicalCap.append c2086g5OK (PhysicalCap.append c2086g6OK c2086g7OK)) (PhysicalCap.append c2086g8OK (PhysicalCap.append c2086g9OK c2086g10OK)))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2086 rfl (by decide +kernel) (by decide +kernel)
def step2088 := priorityStep (7310113333333333333333343/8320000000000000000000000) (52671697333333333333333403/59904000000000000000000000) 1166961264874000000 218498000000 738455246000000
private def c2088g0Quotes : List (ℕ×ℕ) := [(11,2076),(38,2081),(43,2086),(9,2096),(24,2098),(6,2106),(1,2108),(12,2109),(4,2114),(9,2116),(6,2120),(6,2122),(11,2124),(6,2125),(2,2128),(0,2129)]
private def c2088g0 := absTableU 2 7031 c2088g0Quotes
private theorem c2088g0OK : p67.wheel.CapTable c2088g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7031 c2088g0Quotes (by decide +kernel)
private def c2088g1Quotes : List (ℕ×ℕ) := [(8,2132),(16,2135),(1,2138),(1,2139),(3,2140),(5,2142),(7,2143),(3,2146),(4,2147),(3,2148),(7,2150),(3,2152),(1,2153),(0,2154),(10,2155),(0,2157)]
private def c2088g1 := absTableU 2 7242 c2088g1Quotes
private theorem c2088g1OK : p67.wheel.CapTable c2088g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7242 c2088g1Quotes (by decide +kernel)
private def c2088g2Quotes : List (ℕ×ℕ) := [(7,2161),(0,2162),(3,2163),(6,2166),(2,2168),(1,2169),(14,2171),(2,2173),(0,2174),(14,2175),(13,2178),(3,2180),(2,2181),(1,2182),(0,2183),(0,2184)]
private def c2088g2 := absTableU 2 7343 c2088g2Quotes
private theorem c2088g2OK : p67.wheel.CapTable c2088g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7343 c2088g2Quotes (by decide +kernel)
private def c2088g3Quotes : List (ℕ×ℕ) := [(5,2189),(14,2191),(2,2192),(1,2194),(1,2195),(12,2196),(18,2198),(3,2202),(23,2205),(4,2211),(0,2213),(3,2214),(10,2215),(11,2217),(1,2219),(0,2220)]
private def c2088g3 := absTableU 2 7437 c2088g3Quotes
private theorem c2088g3OK : p67.wheel.CapTable c2088g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7437 c2088g3Quotes (by decide +kernel)
private def c2088g4Quotes : List (ℕ×ℕ) := [(17,2222),(26,2224),(0,2230),(2,2231),(8,2232),(11,2235),(4,2237),(12,2239),(17,2244),(1,2247),(1,2248),(9,2249),(19,2252),(0,2256),(23,2257),(0,2264)]
private def c2088g4 := absTableU 2 7563 c2088g4Quotes
private theorem c2088g4OK : p67.wheel.CapTable c2088g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7563 c2088g4Quotes (by decide +kernel)
private def c2088g5Quotes : List (ℕ×ℕ) := [(31,2267),(6,2273),(12,2275),(24,2281),(24,2285),(8,2290),(28,2294),(0,2303)]
private def c2088g5 := absTableU 2 7731 c2088g5Quotes
private theorem c2088g5OK : p67.wheel.CapTable c2088g5 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7731 c2088g5Quotes (by decide +kernel)
def box2088 := ((c2088g0 ++ (c2088g1 ++ c2088g2)) ++ (c2088g3 ++ (c2088g4 ++ c2088g5)))
theorem paid2088 : PrimeHeightJob row job step2088 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2088g0OK (PhysicalCap.append c2088g1OK c2088g2OK)) (PhysicalCap.append c2088g3OK (PhysicalCap.append c2088g4OK c2088g5OK))) row admiss degree 217 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2088 rfl (by decide +kernel) (by decide +kernel)
def step2090 := priorityStep (52671697333333333333333403/59904000000000000000000000) (131776446666666666666666841/149760000000000000000000000) 1161230643343000000 218014000000 737910332000000
private def c2090g0Quotes : List (ℕ×ℕ) := [(18,1939),(7,1944),(8,1948),(5,1953),(4,1955),(3,1956),(3,1957),(1,1958),(4,1959),(12,1961),(6,1962),(11,1964),(5,1965),(8,1967),(1,1970),(0,1971)]
private def c2090g0 := absTableU 2 6546 c2090g0Quotes
private theorem c2090g0OK : p67.wheel.CapTable c2090g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6546 c2090g0Quotes (by decide +kernel)
private def c2090g1Quotes : List (ℕ×ℕ) := [(11,1972),(2,1974),(1,1975),(4,1976),(1,1977),(5,1978),(1,1980),(4,1981),(1,1982),(1,1983),(2,1984),(0,1985),(1,1986),(30,1987),(1,1989),(0,1990)]
private def c2090g1 := absTableU 2 6661 c2090g1Quotes
private theorem c2090g1OK : p67.wheel.CapTable c2090g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6661 c2090g1Quotes (by decide +kernel)
private def c2090g2Quotes : List (ℕ×ℕ) := [(3,1991),(6,1993),(1,1994),(20,1995),(2,1999),(3,2000),(2,2001),(4,2002),(0,2003),(2,2004),(1,2005),(2,2006),(3,2007),(4,2009),(2,2011),(0,2012)]
private def c2090g2 := absTableU 2 6743 c2090g2Quotes
private theorem c2090g2OK : p67.wheel.CapTable c2090g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6743 c2090g2Quotes (by decide +kernel)
private def c2090g3Quotes : List (ℕ×ℕ) := [(1,2013),(7,2014),(6,2016),(5,2017),(4,2018),(2,2020),(5,2021),(0,2022),(2,2023),(1,2024),(2,2025),(5,2026),(5,2028),(4,2030),(1,2031),(0,2032)]
private def c2090g3 := absTableU 2 6818 c2090g3Quotes
private theorem c2090g3OK : p67.wheel.CapTable c2090g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6818 c2090g3Quotes (by decide +kernel)
private def c2090g4Quotes : List (ℕ×ℕ) := [(5,2033),(3,2035),(2,2036),(3,2037),(4,2038),(1,2039),(2,2040),(1,2041),(1,2042),(11,2043),(2,2044),(3,2046),(7,2047),(1,2049),(2,2050),(0,2051)]
private def c2090g4 := absTableU 2 6888 c2090g4Quotes
private theorem c2090g4OK : p67.wheel.CapTable c2090g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6888 c2090g4Quotes (by decide +kernel)
private def c2090g5Quotes : List (ℕ×ℕ) := [(0,2052),(2,2053),(4,2054),(6,2055),(5,2056),(1,2058),(11,2059),(6,2062),(2,2063),(1,2064),(5,2065),(1,2067),(4,2068),(7,2071),(4,2073),(0,2075)]
private def c2090g5 := absTableU 2 6954 c2090g5Quotes
private theorem c2090g5OK : p67.wheel.CapTable c2090g5 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6954 c2090g5Quotes (by decide +kernel)
private def c2090g6Quotes : List (ℕ×ℕ) := [(3,2076),(3,2077),(3,2079),(18,2081),(2,2082),(0,2083),(15,2084),(1,2086),(0,2087),(9,2088),(4,2090),(3,2092),(13,2093),(1,2094),(5,2095),(0,2096)]
private def c2090g6 := absTableU 2 7031 c2090g6Quotes
private theorem c2090g6OK : p67.wheel.CapTable c2090g6 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7031 c2090g6Quotes (by decide +kernel)
private def c2090g7Quotes : List (ℕ×ℕ) := [(8,2098),(9,2101),(0,2103),(4,2104),(9,2106),(2,2110),(8,2111),(1,2114),(12,2115),(0,2120),(24,2122),(5,2125),(7,2127),(9,2131),(26,2133),(0,2141)]
private def c2090g7 := absTableU 2 7136 c2090g7Quotes
private theorem c2090g7OK : p67.wheel.CapTable c2090g7 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7136 c2090g7Quotes (by decide +kernel)
private def c2090g8Quotes : List (ℕ×ℕ) := [(21,2143),(16,2148),(0,2154)]
private def c2090g8 := absTableU 2 7277 c2090g8Quotes
private theorem c2090g8OK : p67.wheel.CapTable c2090g8 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7277 c2090g8Quotes (by decide +kernel)
def box2090 := (((c2090g0 ++ c2090g1) ++ (c2090g2 ++ c2090g3)) ++ ((c2090g4 ++ c2090g5) ++ (c2090g6 ++ (c2090g7 ++ c2090g8))))
theorem paid2090 : PrimeHeightJob row job step2090 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2090g0OK c2090g1OK) (PhysicalCap.append c2090g2OK c2090g3OK)) (PhysicalCap.append (PhysicalCap.append c2090g4OK c2090g5OK) (PhysicalCap.append c2090g6OK (PhysicalCap.append c2090g7OK c2090g8OK)))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2090 rfl (by decide +kernel) (by decide +kernel)
def step2092 := priorityStep (131776446666666666666666841/149760000000000000000000000) (87915766666666666666666783/99840000000000000000000000) 1158324656327000000 217532000000 737366222000000
private def c2092g0Quotes : List (ℕ×ℕ) := [(11,1814),(14,1819),(10,1824),(23,1828),(3,1832),(7,1833),(9,1836),(5,1839),(11,1842),(1,1845),(17,1846),(11,1849),(2,1853),(11,1855),(0,1858),(0,1859)]
private def c2092g0 := absTableU 2 6094 c2092g0Quotes
private theorem c2092g0OK : p67.wheel.CapTable c2092g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6094 c2092g0Quotes (by decide +kernel)
private def c2092g1Quotes : List (ℕ×ℕ) := [(5,1862),(2,1865),(11,1866),(5,1868),(3,1869),(4,1872),(8,1874),(0,1875),(2,1876),(5,1878),(4,1879),(14,1881),(0,1882),(4,1883),(2,1885),(0,1886)]
private def c2092g1 := absTableU 2 6255 c2092g1Quotes
private theorem c2092g1OK : p67.wheel.CapTable c2092g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6255 c2092g1Quotes (by decide +kernel)
private def c2092g2Quotes : List (ℕ×ℕ) := [(25,1887),(3,1891),(5,1892),(1,1894),(9,1895),(8,1896),(5,1900),(0,1901),(2,1902),(13,1905),(5,1908),(0,1910),(5,1911),(10,1912),(5,1913),(0,1915)]
private def c2092g2 := absTableU 2 6342 c2092g2Quotes
private theorem c2092g2OK : p67.wheel.CapTable c2092g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6342 c2092g2Quotes (by decide +kernel)
private def c2092g3Quotes : List (ℕ×ℕ) := [(4,1917),(7,1918),(6,1921),(0,1925),(4,1926),(30,1928),(18,1931),(3,1934),(3,1935),(2,1937),(1,1938),(18,1939),(8,1944),(3,1949),(9,1952),(0,1955)]
private def c2092g3 := absTableU 2 6457 c2092g3Quotes
private theorem c2092g3OK : p67.wheel.CapTable c2092g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6457 c2092g3Quotes (by decide +kernel)
private def c2092g4Quotes : List (ℕ×ℕ) := [(4,1958),(1,1960),(31,1961),(12,1965),(1,1969),(1,1970),(3,1971),(12,1972),(25,1975),(5,1983),(6,1986),(13,1988),(56,1989),(14,2001),(0,2007)]
private def c2092g4 := absTableU 2 6601 c2092g4Quotes
private theorem c2092g4OK : p67.wheel.CapTable c2092g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6601 c2092g4Quotes (by decide +kernel)
def box2092 := ((c2092g0 ++ c2092g1) ++ (c2092g2 ++ (c2092g3 ++ c2092g4)))
theorem paid2092 : PrimeHeightJob row job step2092 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2092g0OK c2092g1OK) (PhysicalCap.append c2092g2OK (PhysicalCap.append c2092g3OK c2092g4OK))) row admiss degree 217 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2092 rfl (by decide +kernel) (by decide +kernel)
def step2094 := priorityStep (87915766666666666666666783/99840000000000000000000000) (32992713333333333333333377/37440000000000000000000000) 1154663218265000000 217051000000 736822913000000
private def c2094g0Quotes : List (ℕ×ℕ) := [(12,1698),(4,1702),(12,1706),(4,1710),(2,1713),(5,1714),(1,1717),(15,1718),(14,1720),(6,1722),(1,1725),(6,1726),(13,1728),(4,1732),(9,1733),(0,1737)]
private def c2094g0 := absTableU 2 5670 c2094g0Quotes
private theorem c2094g0OK : p67.wheel.CapTable c2094g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5670 c2094g0Quotes (by decide +kernel)
private def c2094g1Quotes : List (ℕ×ℕ) := [(8,1739),(9,1741),(4,1746),(2,1747),(12,1748),(2,1750),(1,1751),(6,1752),(5,1754),(1,1756),(11,1757),(0,1759),(4,1760),(0,1762),(8,1763),(0,1765)]
private def c2094g1 := absTableU 2 5808 c2094g1Quotes
private theorem c2094g1OK : p67.wheel.CapTable c2094g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5808 c2094g1Quotes (by decide +kernel)
private def c2094g2Quotes : List (ℕ×ℕ) := [(2,1768),(19,1769),(1,1772),(1,1773),(8,1774),(19,1775),(2,1780),(12,1781),(1,1784),(19,1786),(2,1789),(8,1791),(22,1792),(0,1797),(5,1798),(0,1799)]
private def c2094g2 := absTableU 2 5904 c2094g2Quotes
private theorem c2094g2OK : p67.wheel.CapTable c2094g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5904 c2094g2Quotes (by decide +kernel)
private def c2094g3Quotes : List (ℕ×ℕ) := [(6,1801),(7,1803),(30,1806),(1,1814),(9,1816),(6,1819),(30,1822),(15,1830),(1,1833),(11,1834),(3,1837),(17,1839),(28,1845),(6,1851),(3,1856),(0,1857)]
private def c2094g3 := absTableU 2 6048 c2094g3Quotes
private theorem c2094g3OK : p67.wheel.CapTable c2094g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6048 c2094g3Quotes (by decide +kernel)
private def c2094g4Quotes : List (ℕ×ℕ) := [(3,1869),(32,1872),(0,1882)]
private def c2094g4 := absTableU 2 6282 c2094g4Quotes
private theorem c2094g4OK : p67.wheel.CapTable c2094g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6282 c2094g4Quotes (by decide +kernel)
def box2094 := ((c2094g0 ++ c2094g1) ++ (c2094g2 ++ (c2094g3 ++ c2094g4)))
theorem paid2094 : PrimeHeightJob row job step2094 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2094g0OK c2094g1OK) (PhysicalCap.append c2094g2OK (PhysicalCap.append c2094g3OK c2094g4OK))) row admiss degree 217 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2094 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2094
end ClosedCusp.SmallWheel216
