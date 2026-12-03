import S8.MiddleWheel.R217.Basis
import SmoothPrices.S8CapAppend
namespace ClosedCusp.SmallWheel217
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window217To218Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2080 := priorityStep (252294666666666666666667/288000000000000000000000) (87526953333333333333333449/99840000000000000000000000) 1184532487200000000 217412000000 740642972000000
private def c2080g0Quotes : List (ℕ×ℕ) := [(56,2830),(29,2844),(14,2853),(3,2859),(36,2861),(19,2866),(5,2871),(14,2875),(13,2882),(17,2884),(9,2889),(4,2891),(18,2894),(5,2900),(6,2904),(0,2906)]
private def c2080g0 := absTableU 2 9855 c2080g0Quotes
private theorem c2080g0OK : p73.wheel.CapTable c2080g0 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9855 c2080g0Quotes (by decide +kernel)
private def c2080g1Quotes : List (ℕ×ℕ) := [(2,2907),(2,2908),(8,2909),(8,2911),(8,2914),(0,2915),(6,2916),(3,2918),(2,2919),(0,2920),(9,2921),(7,2923),(7,2927),(8,2928),(3,2929),(0,2930)]
private def c2080g1 := absTableU 2 10122 c2080g1Quotes
private theorem c2080g1OK : p73.wheel.CapTable c2080g1 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10122 c2080g1Quotes (by decide +kernel)
private def c2080g2Quotes : List (ℕ×ℕ) := [(7,2932),(1,2933),(19,2934),(6,2938),(10,2940),(6,2943),(27,2944),(4,2948),(2,2950),(26,2952),(7,2957),(14,2958),(8,2962),(32,2965),(2,2975),(0,2977)]
private def c2080g2 := absTableU 2 10215 c2080g2Quotes
private theorem c2080g2OK : p73.wheel.CapTable c2080g2 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10215 c2080g2Quotes (by decide +kernel)
private def c2080g3Quotes : List (ℕ×ℕ) := [(1,2978),(4,2979),(0,2981),(11,2982),(6,2983),(14,2986),(16,2990),(8,2992),(8,2994),(4,2998),(0,3001),(9,3002),(7,3004),(1,3008),(17,3009),(0,3014)]
private def c2080g3 := absTableU 2 10403 c2080g3Quotes
private theorem c2080g3OK : p73.wheel.CapTable c2080g3 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10403 c2080g3Quotes (by decide +kernel)
private def c2080g4Quotes : List (ℕ×ℕ) := [(0,3015),(5,3016),(11,3018),(12,3022),(3,3025),(10,3026),(31,3030),(1,3037),(2,3038),(8,3040),(25,3042),(2,3047),(21,3048),(3,3057),(4,3059),(0,3061)]
private def c2080g4 := absTableU 2 10551 c2080g4Quotes
private theorem c2080g4OK : p73.wheel.CapTable c2080g4 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10551 c2080g4Quotes (by decide +kernel)
private def c2080g5Quotes : List (ℕ×ℕ) := [(10,3075),(1,3077),(11,3079),(50,3082),(20,3091),(5,3096),(11,3099),(7,3102),(29,3105),(34,3113),(59,3121),(26,3135),(0,3144)]
private def c2080g5 := absTableU 2 10755 c2080g5Quotes
private theorem c2080g5OK : p73.wheel.CapTable c2080g5 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10755 c2080g5Quotes (by decide +kernel)
def box2080 := ((c2080g0 ++ (c2080g1 ++ c2080g2)) ++ (c2080g3 ++ (c2080g4 ++ c2080g5)))
theorem paid2080 : PrimeHeightJob row job step2080 :=
  RowWheel.cap_paid (domain:=p73.wheel) (PhysicalCap.append (PhysicalCap.append c2080g0OK (PhysicalCap.append c2080g1OK c2080g2OK)) (PhysicalCap.append c2080g3OK (PhysicalCap.append c2080g4OK c2080g5OK))) row admiss degree 218 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2080 rfl (by decide +kernel) (by decide +kernel)
def step2082 := priorityStep (87526953333333333333333449/99840000000000000000000000) (131387633333333333333333507/149760000000000000000000000) 1180902766727000000 216930000000 740094826000000
private def c2082g0Quotes : List (ℕ×ℕ) := [(21,2646),(19,2653),(6,2658),(21,2662),(3,2666),(13,2668),(2,2672),(11,2673),(1,2677),(4,2679),(7,2681),(8,2684),(5,2685),(3,2688),(4,2689),(0,2691)]
private def c2082g0 := absTableU 2 9169 c2082g0Quotes
private theorem c2082g0OK : p73.wheel.CapTable c2082g0 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9169 c2082g0Quotes (by decide +kernel)
private def c2082g1Quotes : List (ℕ×ℕ) := [(11,2693),(7,2695),(2,2696),(4,2697),(3,2698),(5,2699),(11,2700),(2,2702),(2,2703),(5,2704),(0,2705),(17,2706),(8,2708),(1,2709),(2,2710),(0,2712)]
private def c2082g1 := absTableU 2 9313 c2082g1Quotes
private theorem c2082g1OK : p73.wheel.CapTable c2082g1 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9313 c2082g1Quotes (by decide +kernel)
private def c2082g2Quotes : List (ℕ×ℕ) := [(1,2714),(6,2715),(9,2716),(6,2718),(1,2721),(4,2722),(3,2724),(2,2725),(4,2727),(1,2729),(4,2730),(4,2732),(0,2734),(8,2735),(11,2738),(0,2741)]
private def c2082g2 := absTableU 2 9413 c2082g2Quotes
private theorem c2082g2OK : p73.wheel.CapTable c2082g2 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9413 c2082g2Quotes (by decide +kernel)
private def c2082g3Quotes : List (ℕ×ℕ) := [(1,2742),(9,2743),(4,2744),(14,2745),(0,2746),(1,2747),(2,2748),(2,2749),(3,2750),(10,2751),(2,2752),(8,2753),(0,2755),(1,2756),(8,2757),(0,2759)]
private def c2082g3 := absTableU 2 9493 c2082g3Quotes
private theorem c2082g3OK : p73.wheel.CapTable c2082g3 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9493 c2082g3Quotes (by decide +kernel)
private def c2082g4Quotes : List (ℕ×ℕ) := [(2,2760),(0,2761),(7,2762),(2,2764),(2,2765),(5,2766),(2,2768),(3,2769),(4,2771),(8,2773),(0,2774),(5,2775),(13,2776),(6,2777),(17,2780),(0,2784)]
private def c2082g4 := absTableU 2 9582 c2082g4Quotes
private theorem c2082g4OK : p73.wheel.CapTable c2082g4 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9582 c2082g4Quotes (by decide +kernel)
private def c2082g5Quotes : List (ℕ×ℕ) := [(5,2785),(2,2786),(5,2787),(11,2788),(3,2791),(10,2794),(3,2795),(20,2797),(1,2801),(5,2802),(2,2804),(2,2805),(2,2806),(6,2808),(1,2809),(0,2810)]
private def c2082g5 := absTableU 2 9678 c2082g5Quotes
private theorem c2082g5OK : p73.wheel.CapTable c2082g5 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9678 c2082g5Quotes (by decide +kernel)
private def c2082g6Quotes : List (ℕ×ℕ) := [(7,2811),(7,2812),(10,2816),(22,2818),(2,2823),(1,2824),(1,2825),(7,2826),(9,2828),(0,2830),(16,2831),(0,2835),(11,2836),(4,2837),(21,2838),(0,2845)]
private def c2082g6 := absTableU 2 9780 c2082g6Quotes
private theorem c2082g6OK : p73.wheel.CapTable c2082g6 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9780 c2082g6Quotes (by decide +kernel)
private def c2082g7Quotes : List (ℕ×ℕ) := [(2,2848),(13,2849),(0,2853),(2,2854),(3,2855),(18,2858),(28,2864),(3,2866),(8,2868),(6,2869),(2,2871),(1,2873),(0,2874),(5,2875),(21,2877),(0,2884)]
private def c2082g7 := absTableU 2 9925 c2082g7Quotes
private theorem c2082g7OK : p73.wheel.CapTable c2082g7 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9925 c2082g7Quotes (by decide +kernel)
private def c2082g8Quotes : List (ℕ×ℕ) := [(8,2894),(7,2897),(1,2898),(1,2900),(0,2902),(54,2903),(3,2918),(13,2919),(66,2923),(0,2939)]
private def c2082g8 := absTableU 2 10086 c2082g8Quotes
private theorem c2082g8OK : p73.wheel.CapTable c2082g8 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10086 c2082g8Quotes (by decide +kernel)
def box2082 := (((c2082g0 ++ c2082g1) ++ (c2082g2 ++ c2082g3)) ++ ((c2082g4 ++ c2082g5) ++ (c2082g6 ++ (c2082g7 ++ c2082g8))))
theorem paid2082 : PrimeHeightJob row job step2082 :=
  RowWheel.cap_paid (domain:=p73.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2082g0OK c2082g1OK) (PhysicalCap.append c2082g2OK c2082g3OK)) (PhysicalCap.append (PhysicalCap.append c2082g4OK c2082g5OK) (PhysicalCap.append c2082g6OK (PhysicalCap.append c2082g7OK c2082g8OK)))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2082 rfl (by decide +kernel) (by decide +kernel)
def step2084 := priorityStep (131387633333333333333333507/149760000000000000000000000) (262969673333333333333333681/299520000000000000000000000) 1175309889560000000 216449000000 739547491000000
private def c2084g0Quotes : List (ℕ×ℕ) := [(13,2470),(12,2474),(11,2476),(23,2478),(0,2481),(13,2482),(8,2486),(9,2488),(13,2491),(2,2492),(21,2494),(6,2497),(2,2500),(9,2501),(0,2505),(0,2506)]
private def c2084g0 := absTableU 2 8484 c2084g0Quotes
private theorem c2084g0OK : p73.wheel.CapTable c2084g0 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 8484 c2084g0Quotes (by decide +kernel)
private def c2084g1Quotes : List (ℕ×ℕ) := [(3,2511),(1,2514),(7,2515),(2,2516),(3,2517),(2,2518),(2,2519),(1,2521),(9,2522),(5,2524),(2,2526),(3,2527),(1,2528),(3,2529),(10,2531),(0,2532)]
private def c2084g1 := absTableU 2 8661 c2084g1Quotes
private theorem c2084g1OK : p73.wheel.CapTable c2084g1 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 8661 c2084g1Quotes (by decide +kernel)
private def c2084g2Quotes : List (ℕ×ℕ) := [(13,2533),(0,2535),(2,2536),(1,2537),(6,2538),(4,2539),(16,2540),(1,2543),(4,2544),(2,2545),(2,2546),(1,2548),(2,2549),(3,2550),(2,2552),(0,2553)]
private def c2084g2 := absTableU 2 8731 c2084g2Quotes
private theorem c2084g2OK : p73.wheel.CapTable c2084g2 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 8731 c2084g2Quotes (by decide +kernel)
private def c2084g3Quotes : List (ℕ×ℕ) := [(4,2554),(4,2555),(3,2556),(0,2557),(1,2558),(0,2559),(1,2560),(1,2561),(7,2562),(14,2563),(2,2564),(1,2565),(4,2566),(3,2567),(2,2568),(0,2571)]
private def c2084g3 := absTableU 2 8806 c2084g3Quotes
private theorem c2084g3OK : p73.wheel.CapTable c2084g3 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 8806 c2084g3Quotes (by decide +kernel)
private def c2084g4Quotes : List (ℕ×ℕ) := [(18,2572),(1,2574),(7,2575),(4,2576),(6,2577),(0,2578),(1,2579),(2,2580),(4,2581),(4,2582),(8,2583),(2,2584),(1,2585),(2,2586),(6,2587),(0,2589)]
private def c2084g4 := absTableU 2 8869 c2084g4Quotes
private theorem c2084g4OK : p73.wheel.CapTable c2084g4 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 8869 c2084g4Quotes (by decide +kernel)
private def c2084g5Quotes : List (ℕ×ℕ) := [(2,2590),(0,2591),(8,2592),(22,2593),(4,2596),(3,2597),(2,2598),(0,2599),(1,2600),(8,2601),(2,2603),(5,2604),(1,2606),(9,2607),(2,2609),(0,2611)]
private def c2084g5 := absTableU 2 8952 c2084g5Quotes
private theorem c2084g5OK : p73.wheel.CapTable c2084g5 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 8952 c2084g5Quotes (by decide +kernel)
private def c2084g6Quotes : List (ℕ×ℕ) := [(1,2613),(5,2614),(8,2617),(3,2620),(8,2622),(1,2625),(8,2626),(2,2628),(1,2629),(1,2630),(2,2631),(2,2632),(17,2634),(1,2637),(18,2638),(0,2640)]
private def c2084g6 := absTableU 2 9049 c2084g6Quotes
private theorem c2084g6OK : p73.wheel.CapTable c2084g6 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9049 c2084g6Quotes (by decide +kernel)
private def c2084g7Quotes : List (ℕ×ℕ) := [(7,2642),(11,2644),(0,2645),(1,2646),(3,2647),(12,2649),(4,2653),(1,2654),(15,2655),(6,2658),(8,2662),(1,2664),(11,2665),(11,2667),(1,2669),(0,2670)]
private def c2084g7 := absTableU 2 9148 c2084g7Quotes
private theorem c2084g7OK : p73.wheel.CapTable c2084g7 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9148 c2084g7Quotes (by decide +kernel)
private def c2084g8Quotes : List (ℕ×ℕ) := [(3,2674),(4,2676),(6,2677),(4,2681),(0,2682),(13,2683),(12,2686),(11,2693),(15,2695),(9,2698),(1,2700),(15,2701),(6,2704),(26,2706),(11,2709),(0,2715)]
private def c2084g8 := absTableU 2 9264 c2084g8Quotes
private theorem c2084g8OK : p73.wheel.CapTable c2084g8 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9264 c2084g8Quotes (by decide +kernel)
private def c2084g9Quotes : List (ℕ×ℕ) := [(23,2716),(16,2724),(7,2731),(23,2735),(25,2743),(0,2746)]
private def c2084g9 := absTableU 2 9422 c2084g9Quotes
private theorem c2084g9OK : p73.wheel.CapTable c2084g9 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 9422 c2084g9Quotes (by decide +kernel)
def box2084 := (((c2084g0 ++ c2084g1) ++ (c2084g2 ++ (c2084g3 ++ c2084g4))) ++ ((c2084g5 ++ c2084g6) ++ (c2084g7 ++ (c2084g8 ++ c2084g9))))
theorem paid2084 : PrimeHeightJob row job step2084 :=
  RowWheel.cap_paid (domain:=p73.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2084g0OK c2084g1OK) (PhysicalCap.append c2084g2OK (PhysicalCap.append c2084g3OK c2084g4OK))) (PhysicalCap.append (PhysicalCap.append c2084g5OK c2084g6OK) (PhysicalCap.append c2084g7OK (PhysicalCap.append c2084g8OK c2084g9OK)))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2084 rfl (by decide +kernel) (by decide +kernel)
def step2086 := priorityStep (262969673333333333333333681/299520000000000000000000000) (7310113333333333333333343/8320000000000000000000000) 1172254172366000000 215969000000 739000965000000
private def c2086g0Quotes : List (ℕ×ℕ) := [(18,2310),(19,2316),(4,2321),(6,2323),(14,2327),(2,2330),(15,2331),(8,2332),(10,2336),(14,2338),(6,2343),(12,2345),(1,2349),(7,2351),(11,2352),(0,2354)]
private def c2086g0 := absTableU 2 7896 c2086g0Quotes
private theorem c2086g0OK : p67.wheel.CapTable c2086g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7896 c2086g0Quotes (by decide +kernel)
private def c2086g1Quotes : List (ℕ×ℕ) := [(4,2355),(1,2357),(15,2358),(9,2361),(1,2365),(0,2366),(4,2367),(3,2368),(19,2369),(0,2372),(3,2374),(12,2376),(8,2377),(0,2379),(9,2380),(0,2383)]
private def c2086g1 := absTableU 2 8065 c2086g1Quotes
private theorem c2086g1OK : p67.wheel.CapTable c2086g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 8065 c2086g1Quotes (by decide +kernel)
private def c2086g2Quotes : List (ℕ×ℕ) := [(3,2386),(4,2387),(4,2388),(11,2389),(1,2392),(4,2393),(0,2394),(13,2395),(2,2397),(3,2399),(4,2402),(4,2403),(1,2405),(8,2406),(4,2407),(0,2409)]
private def c2086g2 := absTableU 2 8172 c2086g2Quotes
private theorem c2086g2OK : p67.wheel.CapTable c2086g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 8172 c2086g2Quotes (by decide +kernel)
private def c2086g3Quotes : List (ℕ×ℕ) := [(2,2410),(22,2411),(1,2413),(7,2414),(1,2416),(1,2417),(4,2418),(2,2421),(7,2422),(8,2426),(5,2428),(2,2429),(4,2430),(2,2432),(6,2433),(0,2435)]
private def c2086g3 := absTableU 2 8255 c2086g3Quotes
private theorem c2086g3OK : p67.wheel.CapTable c2086g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 8255 c2086g3Quotes (by decide +kernel)
private def c2086g4Quotes : List (ℕ×ℕ) := [(6,2436),(1,2437),(5,2438),(2,2439),(12,2440),(2,2444),(10,2445),(6,2447),(10,2450),(3,2453),(5,2454),(15,2457),(3,2460),(5,2461),(5,2462),(0,2464)]
private def c2086g4 := absTableU 2 8358 c2086g4Quotes
private theorem c2086g4OK : p67.wheel.CapTable c2086g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 8358 c2086g4Quotes (by decide +kernel)
private def c2086g5Quotes : List (ℕ×ℕ) := [(3,2466),(1,2468),(6,2469),(25,2473),(26,2478),(7,2482),(0,2483),(0,2484),(11,2485),(1,2488),(57,2489),(2,2500),(6,2502),(1,2504),(45,2505),(0,2520)]
private def c2086g5 := absTableU 2 8472 c2086g5Quotes
private theorem c2086g5OK : p67.wheel.CapTable c2086g5 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 8472 c2086g5Quotes (by decide +kernel)
private def c2086g6Quotes : List (ℕ×ℕ) := [(2,2522),(1,2524),(12,2525),(27,2528),(17,2536),(1,2541),(39,2542),(14,2552),(39,2558),(0,2568)]
private def c2086g6 := absTableU 2 8685 c2086g6Quotes
private theorem c2086g6OK : p67.wheel.CapTable c2086g6 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 8685 c2086g6Quotes (by decide +kernel)
def box2086 := ((c2086g0 ++ (c2086g1 ++ c2086g2)) ++ ((c2086g3 ++ c2086g4) ++ (c2086g5 ++ c2086g6)))
theorem paid2086 : PrimeHeightJob row job step2086 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2086g0OK (PhysicalCap.append c2086g1OK c2086g2OK)) (PhysicalCap.append (PhysicalCap.append c2086g3OK c2086g4OK) (PhysicalCap.append c2086g5OK c2086g6OK))) row admiss degree 218 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2086 rfl (by decide +kernel) (by decide +kernel)
def step2088 := priorityStep (7310113333333333333333343/8320000000000000000000000) (52671697333333333333333403/59904000000000000000000000) 1167968008263000000 215491000000 738455246000000
private def c2088g0Quotes : List (ℕ×ℕ) := [(14,2159),(12,2164),(1,2169),(14,2171),(2,2173),(0,2174),(14,2175),(4,2178),(17,2179),(2,2183),(8,2185),(3,2189),(16,2190),(2,2192),(3,2194),(0,2196)]
private def c2088g0 := absTableU 2 7338 c2088g0Quotes
private theorem c2088g0OK : p67.wheel.CapTable c2088g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7338 c2088g0Quotes (by decide +kernel)
private def c2088g1Quotes : List (ℕ×ℕ) := [(7,2198),(2,2199),(1,2200),(6,2201),(2,2204),(16,2205),(4,2208),(0,2209),(0,2210),(4,2211),(7,2213),(7,2216),(4,2217),(6,2218),(1,2219),(0,2220)]
private def c2088g1 := absTableU 2 7478 c2088g1Quotes
private theorem c2088g1OK : p67.wheel.CapTable c2088g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7478 c2088g1Quotes (by decide +kernel)
private def c2088g2Quotes : List (ℕ×ℕ) := [(17,2222),(2,2224),(0,2225),(10,2226),(8,2227),(3,2229),(2,2231),(14,2232),(8,2236),(1,2238),(1,2239),(9,2240),(15,2243),(2,2245),(1,2247),(0,2248)]
private def c2088g2 := absTableU 2 7563 c2088g2Quotes
private theorem c2088g2OK : p67.wheel.CapTable c2088g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7563 c2088g2Quotes (by decide +kernel)
private def c2088g3Quotes : List (ℕ×ℕ) := [(18,2249),(10,2253),(0,2256),(8,2257),(0,2260),(1,2261),(11,2262),(0,2264),(3,2266),(27,2268),(1,2272),(2,2273),(7,2274),(8,2277),(13,2281),(0,2283)]
private def c2088g3 := absTableU 2 7673 c2088g3Quotes
private theorem c2088g3OK : p67.wheel.CapTable c2088g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7673 c2088g3Quotes (by decide +kernel)
private def c2088g4Quotes : List (ℕ×ℕ) := [(1,2285),(4,2286),(2,2287),(21,2289),(1,2293),(5,2294),(12,2297),(1,2301),(15,2302),(1,2304),(5,2305),(6,2306),(7,2309),(10,2314),(1,2315),(0,2316)]
private def c2088g4 := absTableU 2 7808 c2088g4Quotes
private theorem c2088g4OK : p67.wheel.CapTable c2088g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7808 c2088g4Quotes (by decide +kernel)
private def c2088g5Quotes : List (ℕ×ℕ) := [(10,2318),(4,2321),(4,2323),(11,2325),(4,2329),(18,2330),(8,2332),(10,2336),(9,2338),(7,2341),(18,2344),(28,2351),(18,2356),(2,2361),(8,2362),(0,2365)]
private def c2088g5 := absTableU 2 7924 c2088g5Quotes
private theorem c2088g5OK : p67.wheel.CapTable c2088g5 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7924 c2088g5Quotes (by decide +kernel)
private def c2088g6Quotes : List (ℕ×ℕ) := [(0,2372),(23,2374),(38,2378),(1,2390),(21,2391),(0,2397)]
private def c2088g6 := absTableU 2 8130 c2088g6Quotes
private theorem c2088g6OK : p67.wheel.CapTable c2088g6 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 8130 c2088g6Quotes (by decide +kernel)
def box2088 := ((c2088g0 ++ (c2088g1 ++ c2088g2)) ++ ((c2088g3 ++ c2088g4) ++ (c2088g5 ++ c2088g6)))
theorem paid2088 : PrimeHeightJob row job step2088 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2088g0OK (PhysicalCap.append c2088g1OK c2088g2OK)) (PhysicalCap.append (PhysicalCap.append c2088g3OK c2088g4OK) (PhysicalCap.append c2088g5OK c2088g6OK))) row admiss degree 218 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2088 rfl (by decide +kernel) (by decide +kernel)
def step2090 := priorityStep (52671697333333333333333403/59904000000000000000000000) (131776446666666666666666841/149760000000000000000000000) 1163572542224000000 215014000000 737910332000000
private def c2090g0Quotes : List (ℕ×ℕ) := [(14,2018),(11,2023),(7,2027),(6,2030),(7,2032),(9,2034),(13,2037),(1,2041),(15,2042),(0,2045),(3,2046),(9,2047),(2,2050),(2,2051),(15,2052),(0,2056)]
private def c2090g0 := absTableU 2 6841 c2090g0Quotes
private theorem c2090g0OK : p67.wheel.CapTable c2090g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6841 c2090g0Quotes (by decide +kernel)
private def c2090g1Quotes : List (ℕ×ℕ) := [(3,2057),(1,2058),(8,2059),(12,2061),(1,2064),(5,2065),(1,2067),(2,2068),(1,2069),(1,2071),(5,2072),(4,2073),(2,2075),(3,2076),(0,2077),(0,2078)]
private def c2090g1 := absTableU 2 6972 c2090g1Quotes
private theorem c2090g1OK : p67.wheel.CapTable c2090g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6972 c2090g1Quotes (by decide +kernel)
private def c2090g2Quotes : List (ℕ×ℕ) := [(1,2079),(1,2080),(18,2081),(2,2082),(0,2083),(10,2084),(4,2085),(3,2086),(6,2088),(1,2089),(2,2090),(1,2091),(14,2092),(4,2093),(5,2095),(0,2096)]
private def c2090g2 := absTableU 2 7039 c2090g2Quotes
private theorem c2090g2OK : p67.wheel.CapTable c2090g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7039 c2090g2Quotes (by decide +kernel)
private def c2090g3Quotes : List (ℕ×ℕ) := [(7,2097),(4,2098),(1,2099),(11,2100),(0,2103),(3,2104),(4,2105),(2,2107),(1,2108),(0,2109),(2,2110),(7,2111),(0,2113),(1,2114),(9,2115),(0,2119)]
private def c2090g3 := absTableU 2 7128 c2090g3Quotes
private theorem c2090g3OK : p67.wheel.CapTable c2090g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7128 c2090g3Quotes (by decide +kernel)
private def c2090g4Quotes : List (ℕ×ℕ) := [(6,2120),(4,2122),(1,2123),(11,2124),(3,2125),(1,2126),(0,2127),(2,2128),(4,2129),(2,2131),(5,2132),(0,2133),(1,2134),(3,2135),(12,2137),(0,2138)]
private def c2090g4 := absTableU 2 7198 c2090g4Quotes
private theorem c2090g4OK : p67.wheel.CapTable c2090g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7198 c2090g4Quotes (by decide +kernel)
private def c2090g5Quotes : List (ℕ×ℕ) := [(1,2139),(2,2140),(6,2141),(1,2143),(5,2144),(3,2146),(4,2147),(2,2148),(6,2149),(1,2151),(17,2152),(0,2157),(7,2158),(0,2159),(3,2160),(0,2161)]
private def c2090g5 := absTableU 2 7270 c2090g5Quotes
private theorem c2090g5OK : p67.wheel.CapTable c2090g5 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7270 c2090g5Quotes (by decide +kernel)
private def c2090g6Quotes : List (ℕ×ℕ) := [(0,2162),(0,2163),(6,2164),(2,2167),(2,2168),(1,2169),(14,2171),(2,2173),(0,2174),(5,2175),(5,2176),(2,2177),(17,2178),(7,2181),(2,2185),(0,2187)]
private def c2090g6 := absTableU 2 7351 c2090g6Quotes
private theorem c2090g6OK : p67.wheel.CapTable c2090g6 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7351 c2090g6Quotes (by decide +kernel)
private def c2090g7Quotes : List (ℕ×ℕ) := [(1,2188),(3,2189),(12,2190),(10,2192),(4,2196),(7,2197),(7,2198),(2,2199),(7,2200),(12,2202),(12,2206),(1,2209),(5,2211),(2,2214),(16,2215),(0,2218)]
private def c2090g7 := absTableU 2 7435 c2090g7Quotes
private theorem c2090g7OK : p67.wheel.CapTable c2090g7 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7435 c2090g7Quotes (by decide +kernel)
private def c2090g8Quotes : List (ℕ×ℕ) := [(22,2219),(13,2224),(22,2227),(16,2234),(0,2238)]
private def c2090g8 := absTableU 2 7558 c2090g8Quotes
private theorem c2090g8OK : p67.wheel.CapTable c2090g8 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7558 c2090g8Quotes (by decide +kernel)
def box2090 := (((c2090g0 ++ c2090g1) ++ (c2090g2 ++ c2090g3)) ++ ((c2090g4 ++ c2090g5) ++ (c2090g6 ++ (c2090g7 ++ c2090g8))))
theorem paid2090 : PrimeHeightJob row job step2090 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2090g0OK c2090g1OK) (PhysicalCap.append c2090g2OK c2090g3OK)) (PhysicalCap.append (PhysicalCap.append c2090g4OK c2090g5OK) (PhysicalCap.append c2090g6OK (PhysicalCap.append c2090g7OK c2090g8OK)))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2090 rfl (by decide +kernel) (by decide +kernel)
def step2092 := priorityStep (131776446666666666666666841/149760000000000000000000000) (87915766666666666666666783/99840000000000000000000000) 1159207416542000000 214538000000 737366222000000
private def c2092g0Quotes : List (ℕ×ℕ) := [(9,1886),(22,1890),(5,1892),(1,1894),(15,1895),(9,1899),(1,1902),(6,1904),(7,1907),(5,1908),(0,1910),(5,1911),(10,1912),(0,1913),(8,1914),(0,1917)]
private def c2092g0 := absTableU 2 6339 c2092g0Quotes
private theorem c2092g0OK : p67.wheel.CapTable c2092g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6339 c2092g0Quotes (by decide +kernel)
private def c2092g1Quotes : List (ℕ×ℕ) := [(0,1918),(6,1919),(1,1921),(1,1922),(2,1923),(0,1925),(2,1926),(1,1927),(4,1928),(3,1929),(21,1930),(1,1931),(9,1932),(6,1933),(3,1934),(0,1935)]
private def c2092g1 := absTableU 2 6462 c2092g1Quotes
private theorem c2092g1OK : p67.wheel.CapTable c2092g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6462 c2092g1Quotes (by decide +kernel)
private def c2092g2Quotes : List (ℕ×ℕ) := [(1,1939),(7,1940),(1,1941),(0,1942),(5,1943),(1,1944),(3,1945),(1,1947),(0,1948),(1,1949),(1,1950),(3,1952),(3,1953),(1,1954),(4,1955),(0,1956)]
private def c2092g2 := absTableU 2 6546 c2092g2Quotes
private theorem c2092g2OK : p67.wheel.CapTable c2092g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6546 c2092g2Quotes (by decide +kernel)
private def c2092g3Quotes : List (ℕ×ℕ) := [(1,1958),(2,1959),(1,1960),(12,1961),(6,1962),(11,1964),(4,1965),(0,1966),(6,1967),(3,1969),(18,1971),(1,1975),(6,1976),(4,1978),(0,1979),(0,1980)]
private def c2092g3 := absTableU 2 6601 c2092g3Quotes
private theorem c2092g3OK : p67.wheel.CapTable c2092g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6601 c2092g3Quotes (by decide +kernel)
private def c2092g4Quotes : List (ℕ×ℕ) := [(4,1981),(3,1982),(2,1984),(0,1985),(1,1986),(32,1987),(1,1990),(1,1991),(1,1992),(8,1993),(1,1995),(1,1996),(19,1997),(6,2000),(5,2002),(0,2004)]
private def c2092g4 := absTableU 2 6693 c2092g4Quotes
private theorem c2092g4OK : p67.wheel.CapTable c2092g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6693 c2092g4Quotes (by decide +kernel)
private def c2092g5Quotes : List (ℕ×ℕ) := [(1,2005),(2,2006),(3,2007),(1,2009),(2,2010),(7,2011),(1,2013),(7,2014),(17,2016),(2,2020),(3,2021),(5,2022),(1,2024),(2,2025),(5,2026),(0,2028)]
private def c2092g5 := absTableU 2 6796 c2092g5Quotes
private theorem c2092g5OK : p67.wheel.CapTable c2092g5 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6796 c2092g5Quotes (by decide +kernel)
private def c2092g6Quotes : List (ℕ×ℕ) := [(8,2029),(4,2032),(1,2033),(3,2034),(3,2035),(16,2036),(1,2041),(1,2042),(11,2043),(2,2044),(11,2046),(4,2049),(20,2051),(3,2057),(5,2058),(0,2060)]
private def c2092g6 := absTableU 2 6874 c2092g6Quotes
private theorem c2092g6OK : p67.wheel.CapTable c2092g6 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6874 c2092g6Quotes (by decide +kernel)
private def c2092g7Quotes : List (ℕ×ℕ) := [(1,2064),(5,2065),(17,2067),(14,2074),(20,2080),(31,2082),(0,2090)]
private def c2092g7 := absTableU 2 7000 c2092g7Quotes
private theorem c2092g7OK : p67.wheel.CapTable c2092g7 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 7000 c2092g7Quotes (by decide +kernel)
def box2092 := (((c2092g0 ++ c2092g1) ++ (c2092g2 ++ c2092g3)) ++ ((c2092g4 ++ c2092g5) ++ (c2092g6 ++ c2092g7)))
theorem paid2092 : PrimeHeightJob row job step2092 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2092g0OK c2092g1OK) (PhysicalCap.append c2092g2OK c2092g3OK)) (PhysicalCap.append (PhysicalCap.append c2092g4OK c2092g5OK) (PhysicalCap.append c2092g6OK c2092g7OK))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2092 rfl (by decide +kernel) (by decide +kernel)
def step2094 := priorityStep (87915766666666666666666783/99840000000000000000000000) (32992713333333333333333377/37440000000000000000000000) 1154172927464000000 214064000000 736822913000000
private def c2094g0Quotes : List (ℕ×ℕ) := [(11,1762),(8,1766),(5,1769),(13,1770),(1,1772),(1,1773),(16,1774),(18,1778),(3,1782),(4,1783),(1,1784),(16,1786),(4,1788),(9,1790),(4,1792),(0,1793)]
private def c2094g0 := absTableU 2 5886 c2094g0Quotes
private theorem c2094g0OK : p67.wheel.CapTable c2094g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 5886 c2094g0Quotes (by decide +kernel)
private def c2094g1Quotes : List (ℕ×ℕ) := [(1,1795),(2,1796),(0,1797),(5,1798),(9,1799),(4,1802),(1,1803),(3,1804),(1,1805),(2,1806),(9,1807),(5,1808),(10,1811),(0,1813),(1,1814),(0,1816)]
private def c2094g1 := absTableU 2 6028 c2094g1Quotes
private theorem c2094g1OK : p67.wheel.CapTable c2094g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6028 c2094g1Quotes (by decide +kernel)
private def c2094g2Quotes : List (ℕ×ℕ) := [(0,1817),(5,1818),(1,1819),(4,1820),(1,1822),(5,1823),(3,1824),(1,1825),(1,1826),(2,1827),(11,1828),(2,1830),(8,1831),(3,1832),(1,1833),(0,1834)]
private def c2094g2 := absTableU 2 6099 c2094g2Quotes
private theorem c2094g2OK : p67.wheel.CapTable c2094g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6099 c2094g2Quotes (by decide +kernel)
private def c2094g3Quotes : List (ℕ×ℕ) := [(1,1835),(5,1836),(0,1837),(2,1838),(2,1839),(11,1840),(2,1843),(1,1845),(0,1846),(11,1847),(4,1848),(2,1849),(5,1850),(0,1851),(1,1852),(0,1853)]
private def c2094g3 := absTableU 2 6166 c2094g3Quotes
private theorem c2094g3OK : p67.wheel.CapTable c2094g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6166 c2094g3Quotes (by decide +kernel)
private def c2094g4Quotes : List (ℕ×ℕ) := [(0,1854),(0,1855),(5,1856),(4,1857),(0,1858),(7,1859),(2,1861),(2,1862),(0,1863),(1,1864),(2,1865),(11,1866),(5,1868),(2,1869),(0,1871),(0,1872)]
private def c2094g4 := absTableU 2 6230 c2094g4Quotes
private theorem c2094g4OK : p67.wheel.CapTable c2094g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6230 c2094g4Quotes (by decide +kernel)
private def c2094g5Quotes : List (ℕ×ℕ) := [(2,1873),(8,1874),(0,1875),(1,1876),(0,1877),(8,1878),(1,1880),(14,1881),(0,1882),(2,1883),(1,1884),(2,1885),(2,1886),(3,1887),(2,1888),(0,1890)]
private def c2094g5 := absTableU 2 6288 c2094g5Quotes
private theorem c2094g5OK : p67.wheel.CapTable c2094g5 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6288 c2094g5Quotes (by decide +kernel)
private def c2094g6Quotes : List (ℕ×ℕ) := [(7,1891),(1,1893),(1,1894),(9,1895),(0,1896),(1,1897),(2,1898),(9,1899),(2,1902),(3,1905),(1,1906),(13,1907),(6,1910),(11,1912),(4,1914),(0,1915)]
private def c2094g6 := absTableU 2 6368 c2094g6Quotes
private theorem c2094g6OK : p67.wheel.CapTable c2094g6 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6368 c2094g6Quotes (by decide +kernel)
private def c2094g7Quotes : List (ℕ×ℕ) := [(4,1917),(7,1918),(6,1921),(0,1925),(4,1926),(8,1928),(11,1930),(11,1931),(20,1932),(3,1935),(6,1937),(24,1940),(8,1948),(8,1953),(0,1956)]
private def c2094g7 := absTableU 2 6457 c2094g7Quotes
private theorem c2094g7OK : p67.wheel.CapTable c2094g7 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 6457 c2094g7Quotes (by decide +kernel)
def box2094 := (((c2094g0 ++ c2094g1) ++ (c2094g2 ++ c2094g3)) ++ ((c2094g4 ++ c2094g5) ++ (c2094g6 ++ c2094g7)))
theorem paid2094 : PrimeHeightJob row job step2094 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2094g0OK c2094g1OK) (PhysicalCap.append c2094g2OK c2094g3OK)) (PhysicalCap.append (PhysicalCap.append c2094g4OK c2094g5OK) (PhysicalCap.append c2094g6OK c2094g7OK))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2094 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2094
end ClosedCusp.SmallWheel217
