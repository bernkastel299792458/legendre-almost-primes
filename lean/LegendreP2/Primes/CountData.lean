import LegendreP2.Primes.CountBlocks

/-! F8/P1, blueprint §3. Generated integer slab certificates from count_slabs.py.
Each row checks the prime count and both integer power comparisons in the kernel. -/
namespace LegendreP2.Primes

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem mask_value : divisorMask 256 = 16674490806895842671659008751776385350270324508909651849955453691538889375930032935391666564679008085339616000 := by decide +kernel

private theorem prefix6 : CountPrefix 6 3 202 :=
  countPrefix_step (d := 2) (l := 101) countPrefix_start (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix10 : CountPrefix 10 4 381 :=
  countPrefix_step (d := 1) (l := 179) prefix6 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix12 : CountPrefix 12 5 602 :=
  countPrefix_step (d := 1) (l := 221) prefix10 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix16 : CountPrefix 16 6 838 :=
  countPrefix_step (d := 1) (l := 236) prefix12 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix18 : CountPrefix 18 7 1099 :=
  countPrefix_step (d := 1) (l := 261) prefix16 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix22 : CountPrefix 22 8 1370 :=
  countPrefix_step (d := 1) (l := 271) prefix18 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix28 : CountPrefix 28 9 1659 :=
  countPrefix_step (d := 1) (l := 289) prefix22 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix30 : CountPrefix 30 10 1969 :=
  countPrefix_step (d := 1) (l := 310) prefix28 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix36 : CountPrefix 36 11 2286 :=
  countPrefix_step (d := 1) (l := 317) prefix30 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix40 : CountPrefix 40 12 2619 :=
  countPrefix_step (d := 1) (l := 333) prefix36 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix42 : CountPrefix 42 13 2961 :=
  countPrefix_step (d := 1) (l := 342) prefix40 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix46 : CountPrefix 46 14 3308 :=
  countPrefix_step (d := 1) (l := 347) prefix42 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix52 : CountPrefix 52 15 3663 :=
  countPrefix_step (d := 1) (l := 355) prefix46 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix58 : CountPrefix 58 16 4029 :=
  countPrefix_step (d := 1) (l := 366) prefix52 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix66 : CountPrefix 66 18 4781 :=
  countPrefix_step (d := 2) (l := 376) prefix58 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix72 : CountPrefix 72 20 5557 :=
  countPrefix_step (d := 2) (l := 388) prefix66 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix78 : CountPrefix 78 21 5953 :=
  countPrefix_step (d := 1) (l := 396) prefix72 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix82 : CountPrefix 82 22 6356 :=
  countPrefix_step (d := 1) (l := 403) prefix78 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix88 : CountPrefix 88 23 6764 :=
  countPrefix_step (d := 1) (l := 408) prefix82 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix96 : CountPrefix 96 24 7178 :=
  countPrefix_step (d := 1) (l := 414) prefix88 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix102 : CountPrefix 102 26 8022 :=
  countPrefix_step (d := 2) (l := 422) prefix96 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix106 : CountPrefix 106 27 8449 :=
  countPrefix_step (d := 1) (l := 427) prefix102 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix108 : CountPrefix 108 28 8880 :=
  countPrefix_step (d := 1) (l := 431) prefix106 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix112 : CountPrefix 112 29 9313 :=
  countPrefix_step (d := 1) (l := 433) prefix108 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix126 : CountPrefix 126 30 9749 :=
  countPrefix_step (d := 1) (l := 436) prefix112 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix136 : CountPrefix 136 32 10643 :=
  countPrefix_step (d := 2) (l := 447) prefix126 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix150 : CountPrefix 150 35 12005 :=
  countPrefix_step (d := 3) (l := 454) prefix136 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix162 : CountPrefix 162 37 12931 :=
  countPrefix_step (d := 2) (l := 463) prefix150 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix178 : CountPrefix 178 40 14341 :=
  countPrefix_step (d := 3) (l := 470) prefix162 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix192 : CountPrefix 192 43 15775 :=
  countPrefix_step (d := 3) (l := 478) prefix178 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix210 : CountPrefix 210 46 17230 :=
  countPrefix_step (d := 3) (l := 485) prefix192 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix228 : CountPrefix 228 49 18712 :=
  countPrefix_step (d := 3) (l := 494) prefix210 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix250 : CountPrefix 250 53 20716 :=
  countPrefix_step (d := 4) (l := 501) prefix228 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix270 : CountPrefix 270 57 22756 :=
  countPrefix_step (d := 4) (l := 510) prefix250 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix282 : CountPrefix 282 60 24307 :=
  countPrefix_step (d := 3) (l := 517) prefix270 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix310 : CountPrefix 310 63 25870 :=
  countPrefix_step (d := 3) (l := 521) prefix282 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix346 : CountPrefix 346 68 28515 :=
  countPrefix_step (d := 5) (l := 529) prefix310 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix378 : CountPrefix 378 74 31755 :=
  countPrefix_step (d := 6) (l := 540) prefix346 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix418 : CountPrefix 418 80 35043 :=
  countPrefix_step (d := 6) (l := 548) prefix378 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix456 : CountPrefix 456 87 38942 :=
  countPrefix_step (d := 7) (l := 557) prefix418 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix490 : CountPrefix 490 93 42332 :=
  countPrefix_step (d := 6) (l := 565) prefix456 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix540 : CountPrefix 540 99 45764 :=
  countPrefix_step (d := 6) (l := 572) prefix490 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix598 : CountPrefix 598 108 50993 :=
  countPrefix_step (d := 9) (l := 581) prefix540 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix646 : CountPrefix 646 117 56303 :=
  countPrefix_step (d := 9) (l := 590) prefix598 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix700 : CountPrefix 700 125 61079 :=
  countPrefix_step (d := 8) (l := 597) prefix646 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix760 : CountPrefix 760 134 66524 :=
  countPrefix_step (d := 9) (l := 605) prefix700 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix828 : CountPrefix 828 144 72644 :=
  countPrefix_step (d := 10) (l := 612) prefix760 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix910 : CountPrefix 910 155 79464 :=
  countPrefix_step (d := 11) (l := 620) prefix828 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix1008 : CountPrefix 1008 168 87641 :=
  countPrefix_step (d := 13) (l := 629) prefix910 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix1096 : CountPrefix 1096 183 97211 :=
  countPrefix_step (d := 15) (l := 638) prefix1008 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix1212 : CountPrefix 1212 197 106255 :=
  countPrefix_step (d := 14) (l := 646) prefix1096 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix1320 : CountPrefix 1320 215 118045 :=
  countPrefix_step (d := 18) (l := 655) prefix1212 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix1458 : CountPrefix 1458 231 128653 :=
  countPrefix_step (d := 16) (l := 663) prefix1320 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix1606 : CountPrefix 1606 252 142765 :=
  countPrefix_step (d := 21) (l := 672) prefix1458 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix1776 : CountPrefix 1776 274 157747 :=
  countPrefix_step (d := 22) (l := 681) prefix1606 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix1986 : CountPrefix 1986 299 174997 :=
  countPrefix_step (d := 25) (l := 690) prefix1776 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix2212 : CountPrefix 2212 329 196027 :=
  countPrefix_step (d := 30) (l := 701) prefix1986 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix2440 : CountPrefix 2440 361 218779 :=
  countPrefix_step (d := 32) (l := 711) prefix2212 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix2706 : CountPrefix 2706 393 241819 :=
  countPrefix_step (d := 32) (l := 720) prefix2440 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix3010 : CountPrefix 3010 431 269521 :=
  countPrefix_step (d := 38) (l := 729) prefix2706 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix3360 : CountPrefix 3360 473 300559 :=
  countPrefix_step (d := 42) (l := 739) prefix3010 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix3738 : CountPrefix 3738 521 336511 :=
  countPrefix_step (d := 48) (l := 749) prefix3360 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix4158 : CountPrefix 4158 572 375220 :=
  countPrefix_step (d := 51) (l := 759) prefix3738 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix4650 : CountPrefix 4650 628 418284 :=
  countPrefix_step (d := 56) (l := 769) prefix4158 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix5162 : CountPrefix 5162 687 464245 :=
  countPrefix_step (d := 59) (l := 779) prefix4650 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix5674 : CountPrefix 5674 747 511585 :=
  countPrefix_step (d := 60) (l := 789) prefix5162 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix6186 : CountPrefix 6186 804 557071 :=
  countPrefix_step (d := 57) (l := 798) prefix5674 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix6698 : CountPrefix 6698 863 604625 :=
  countPrefix_step (d := 59) (l := 806) prefix6186 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix7210 : CountPrefix 7210 920 650966 :=
  countPrefix_step (d := 57) (l := 813) prefix6698 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix7722 : CountPrefix 7722 979 699346 :=
  countPrefix_step (d := 59) (l := 820) prefix7210 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix8234 : CountPrefix 8234 1033 743950 :=
  countPrefix_step (d := 54) (l := 826) prefix7722 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix8746 : CountPrefix 8746 1090 791374 :=
  countPrefix_step (d := 57) (l := 832) prefix8234 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix9258 : CountPrefix 9258 1147 839140 :=
  countPrefix_step (d := 57) (l := 838) prefix8746 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix9770 : CountPrefix 9770 1205 888034 :=
  countPrefix_step (d := 58) (l := 843) prefix9258 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix10282 : CountPrefix 10282 1261 935522 :=
  countPrefix_step (d := 56) (l := 848) prefix9770 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix10794 : CountPrefix 10794 1314 980678 :=
  countPrefix_step (d := 53) (l := 852) prefix10282 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix11306 : CountPrefix 11306 1366 1025242 :=
  countPrefix_step (d := 52) (l := 857) prefix10794 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix11818 : CountPrefix 11818 1416 1068292 :=
  countPrefix_step (d := 50) (l := 861) prefix11306 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix12330 : CountPrefix 12330 1473 1117597 :=
  countPrefix_step (d := 57) (l := 865) prefix11818 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix12842 : CountPrefix 12842 1531 1167999 :=
  countPrefix_step (d := 58) (l := 869) prefix12330 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix13354 : CountPrefix 13354 1585 1215141 :=
  countPrefix_step (d := 54) (l := 873) prefix12842 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix13866 : CountPrefix 13866 1637 1260745 :=
  countPrefix_step (d := 52) (l := 877) prefix13354 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix14378 : CountPrefix 14378 1684 1302105 :=
  countPrefix_step (d := 47) (l := 880) prefix13866 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix14890 : CountPrefix 14890 1744 1355085 :=
  countPrefix_step (d := 60) (l := 883) prefix14378 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix15402 : CountPrefix 15402 1800 1404757 :=
  countPrefix_step (d := 56) (l := 887) prefix14890 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix15914 : CountPrefix 15914 1855 1453707 :=
  countPrefix_step (d := 55) (l := 890) prefix15402 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix16426 : CountPrefix 16426 1903 1496571 :=
  countPrefix_step (d := 48) (l := 893) prefix15914 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix16938 : CountPrefix 16938 1954 1542267 :=
  countPrefix_step (d := 51) (l := 896) prefix16426 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix17450 : CountPrefix 17450 2007 1589914 :=
  countPrefix_step (d := 53) (l := 899) prefix16938 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix17962 : CountPrefix 17962 2059 1636766 :=
  countPrefix_step (d := 52) (l := 901) prefix17450 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix18474 : CountPrefix 18474 2116 1688294 :=
  countPrefix_step (d := 57) (l := 904) prefix17962 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix18986 : CountPrefix 18986 2158 1726388 :=
  countPrefix_step (d := 42) (l := 907) prefix18474 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix19498 : CountPrefix 19498 2212 1775474 :=
  countPrefix_step (d := 54) (l := 909) prefix18986 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix20010 : CountPrefix 20010 2262 1821074 :=
  countPrefix_step (d := 50) (l := 912) prefix19498 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix20522 : CountPrefix 20522 2316 1870430 :=
  countPrefix_step (d := 54) (l := 914) prefix20010 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix21034 : CountPrefix 21034 2367 1917146 :=
  countPrefix_step (d := 51) (l := 916) prefix20522 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix21546 : CountPrefix 21546 2417 1963096 :=
  countPrefix_step (d := 50) (l := 919) prefix21034 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix22058 : CountPrefix 22058 2471 2012830 :=
  countPrefix_step (d := 54) (l := 921) prefix21546 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix22570 : CountPrefix 22570 2522 2059903 :=
  countPrefix_step (d := 51) (l := 923) prefix22058 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix23082 : CountPrefix 23082 2578 2111703 :=
  countPrefix_step (d := 56) (l := 925) prefix22570 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix23594 : CountPrefix 23594 2624 2154345 :=
  countPrefix_step (d := 46) (l := 927) prefix23082 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix24106 : CountPrefix 24106 2682 2208227 :=
  countPrefix_step (d := 58) (l := 929) prefix23594 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix24618 : CountPrefix 24618 2727 2250122 :=
  countPrefix_step (d := 45) (l := 931) prefix24106 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix25130 : CountPrefix 25130 2774 2293973 :=
  countPrefix_step (d := 47) (l := 933) prefix24618 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix25642 : CountPrefix 25642 2824 2340723 :=
  countPrefix_step (d := 50) (l := 935) prefix25130 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix26154 : CountPrefix 26154 2874 2387573 :=
  countPrefix_step (d := 50) (l := 937) prefix25642 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix26666 : CountPrefix 26666 2922 2432645 :=
  countPrefix_step (d := 48) (l := 939) prefix26154 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix27178 : CountPrefix 27178 2976 2483405 :=
  countPrefix_step (d := 54) (l := 940) prefix26666 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix27690 : CountPrefix 27690 3019 2523911 :=
  countPrefix_step (d := 43) (l := 942) prefix27178 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix28202 : CountPrefix 28202 3074 2575831 :=
  countPrefix_step (d := 55) (l := 944) prefix27690 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix28714 : CountPrefix 28714 3128 2626915 :=
  countPrefix_step (d := 54) (l := 946) prefix28202 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix29226 : CountPrefix 29226 3177 2673318 :=
  countPrefix_step (d := 49) (l := 947) prefix28714 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix29738 : CountPrefix 29738 3223 2716972 :=
  countPrefix_step (d := 46) (l := 949) prefix29226 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix30250 : CountPrefix 30250 3270 2761669 :=
  countPrefix_step (d := 47) (l := 951) prefix29738 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix30762 : CountPrefix 30762 3316 2805461 :=
  countPrefix_step (d := 46) (l := 952) prefix30250 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix31274 : CountPrefix 31274 3372 2858885 :=
  countPrefix_step (d := 56) (l := 954) prefix30762 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix31786 : CountPrefix 31786 3417 2901860 :=
  countPrefix_step (d := 45) (l := 955) prefix31274 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix32298 : CountPrefix 32298 3462 2944925 :=
  countPrefix_step (d := 45) (l := 957) prefix31786 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix32810 : CountPrefix 32810 3519 2999531 :=
  countPrefix_step (d := 57) (l := 958) prefix32298 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix33322 : CountPrefix 33322 3567 3045611 :=
  countPrefix_step (d := 48) (l := 960) prefix32810 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix33834 : CountPrefix 33834 3624 3100388 :=
  countPrefix_step (d := 57) (l := 961) prefix33322 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix34346 : CountPrefix 34346 3670 3144640 :=
  countPrefix_step (d := 46) (l := 962) prefix33834 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix34858 : CountPrefix 34858 3721 3193804 :=
  countPrefix_step (d := 51) (l := 964) prefix34346 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix35370 : CountPrefix 35370 3767 3238194 :=
  countPrefix_step (d := 46) (l := 965) prefix34858 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix35882 : CountPrefix 35882 3812 3281709 :=
  countPrefix_step (d := 45) (l := 967) prefix35370 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix36394 : CountPrefix 36394 3861 3329141 :=
  countPrefix_step (d := 49) (l := 968) prefix35882 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix36906 : CountPrefix 36906 3913 3379529 :=
  countPrefix_step (d := 52) (l := 969) prefix36394 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix37418 : CountPrefix 37418 3961 3426089 :=
  countPrefix_step (d := 48) (l := 970) prefix36906 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix37930 : CountPrefix 37930 4009 3472745 :=
  countPrefix_step (d := 48) (l := 972) prefix37418 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix38442 : CountPrefix 38442 4053 3515557 :=
  countPrefix_step (d := 44) (l := 973) prefix37930 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix38954 : CountPrefix 38954 4103 3564257 :=
  countPrefix_step (d := 50) (l := 974) prefix38442 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix39466 : CountPrefix 39466 4154 3613982 :=
  countPrefix_step (d := 51) (l := 975) prefix38954 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix39978 : CountPrefix 39978 4200 3658924 :=
  countPrefix_step (d := 46) (l := 977) prefix39466 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix40490 : CountPrefix 40490 4244 3701956 :=
  countPrefix_step (d := 44) (l := 978) prefix39978 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix41002 : CountPrefix 41002 4291 3747969 :=
  countPrefix_step (d := 47) (l := 979) prefix40490 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix41514 : CountPrefix 41514 4341 3796969 :=
  countPrefix_step (d := 50) (l := 980) prefix41002 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix42026 : CountPrefix 42026 4396 3850924 :=
  countPrefix_step (d := 55) (l := 981) prefix41514 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix42538 : CountPrefix 42538 4449 3902970 :=
  countPrefix_step (d := 53) (l := 982) prefix42026 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix43050 : CountPrefix 43050 4499 3952170 :=
  countPrefix_step (d := 50) (l := 984) prefix42538 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix43562 : CountPrefix 43562 4537 3989600 :=
  countPrefix_step (d := 38) (l := 985) prefix43050 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix44074 : CountPrefix 44074 4587 4038900 :=
  countPrefix_step (d := 50) (l := 986) prefix43562 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix44586 : CountPrefix 44586 4634 4085289 :=
  countPrefix_step (d := 47) (l := 987) prefix44074 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix45098 : CountPrefix 45098 4681 4131725 :=
  countPrefix_step (d := 47) (l := 988) prefix44586 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix45610 : CountPrefix 45610 4727 4177219 :=
  countPrefix_step (d := 46) (l := 989) prefix45098 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix46122 : CountPrefix 46122 4771 4220779 :=
  countPrefix_step (d := 44) (l := 990) prefix45610 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix46634 : CountPrefix 46634 4818 4267356 :=
  countPrefix_step (d := 47) (l := 991) prefix46122 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix47146 : CountPrefix 47146 4864 4312988 :=
  countPrefix_step (d := 46) (l := 992) prefix46634 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix47658 : CountPrefix 47658 4913 4361645 :=
  countPrefix_step (d := 49) (l := 993) prefix47146 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix48170 : CountPrefix 48170 4959 4407369 :=
  countPrefix_step (d := 46) (l := 994) prefix47658 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix48682 : CountPrefix 48682 5008 4456124 :=
  countPrefix_step (d := 49) (l := 995) prefix48170 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix49194 : CountPrefix 49194 5056 4503932 :=
  countPrefix_step (d := 48) (l := 996) prefix48682 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix49706 : CountPrefix 49706 5104 4551788 :=
  countPrefix_step (d := 48) (l := 997) prefix49194 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix50218 : CountPrefix 50218 5154 4601688 :=
  countPrefix_step (d := 50) (l := 998) prefix49706 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix50730 : CountPrefix 50730 5198 4645644 :=
  countPrefix_step (d := 44) (l := 999) prefix50218 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix51242 : CountPrefix 51242 5244 4691644 :=
  countPrefix_step (d := 46) (l := 1000) prefix50730 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix51754 : CountPrefix 51754 5295 4742695 :=
  countPrefix_step (d := 51) (l := 1001) prefix51242 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix52266 : CountPrefix 52266 5343 4790791 :=
  countPrefix_step (d := 48) (l := 1002) prefix51754 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix52778 : CountPrefix 52778 5387 4834923 :=
  countPrefix_step (d := 44) (l := 1003) prefix52266 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix53290 : CountPrefix 53290 5436 4884119 :=
  countPrefix_step (d := 49) (l := 1004) prefix52778 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix53802 : CountPrefix 53802 5481 4929299 :=
  countPrefix_step (d := 45) (l := 1004) prefix53290 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix54314 : CountPrefix 54314 5524 4972514 :=
  countPrefix_step (d := 43) (l := 1005) prefix53802 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix54826 : CountPrefix 54826 5575 5023820 :=
  countPrefix_step (d := 51) (l := 1006) prefix54314 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix55338 : CountPrefix 55338 5620 5069135 :=
  countPrefix_step (d := 45) (l := 1007) prefix54826 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix55850 : CountPrefix 55850 5670 5119535 :=
  countPrefix_step (d := 50) (l := 1008) prefix55338 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix56362 : CountPrefix 56362 5713 5162922 :=
  countPrefix_step (d := 43) (l := 1009) prefix55850 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix56874 : CountPrefix 56874 5766 5216452 :=
  countPrefix_step (d := 53) (l := 1010) prefix56362 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix57386 : CountPrefix 57386 5819 5269982 :=
  countPrefix_step (d := 53) (l := 1010) prefix56874 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix57898 : CountPrefix 57898 5864 5315477 :=
  countPrefix_step (d := 45) (l := 1011) prefix57386 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix58410 : CountPrefix 58410 5913 5365065 :=
  countPrefix_step (d := 49) (l := 1012) prefix57898 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix58922 : CountPrefix 58922 5956 5408624 :=
  countPrefix_step (d := 43) (l := 1013) prefix58410 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix59434 : CountPrefix 59434 6008 5461352 :=
  countPrefix_step (d := 52) (l := 1014) prefix58922 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix59946 : CountPrefix 59946 6052 5505968 :=
  countPrefix_step (d := 44) (l := 1014) prefix59434 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix60458 : CountPrefix 60458 6098 5552658 :=
  countPrefix_step (d := 46) (l := 1015) prefix59946 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix60970 : CountPrefix 60970 6145 5600410 :=
  countPrefix_step (d := 47) (l := 1016) prefix60458 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix61482 : CountPrefix 61482 6183 5639056 :=
  countPrefix_step (d := 38) (l := 1017) prefix60970 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix61994 : CountPrefix 61994 6232 5688938 :=
  countPrefix_step (d := 49) (l := 1018) prefix61482 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix62506 : CountPrefix 62506 6276 5733730 :=
  countPrefix_step (d := 44) (l := 1018) prefix61994 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix63018 : CountPrefix 63018 6320 5778566 :=
  countPrefix_step (d := 44) (l := 1019) prefix62506 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix63530 : CountPrefix 63530 6367 5826506 :=
  countPrefix_step (d := 47) (l := 1020) prefix63018 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix64042 : CountPrefix 64042 6418 5878577 :=
  countPrefix_step (d := 51) (l := 1021) prefix63530 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix64554 : CountPrefix 64554 6455 5916354 :=
  countPrefix_step (d := 37) (l := 1021) prefix64042 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private theorem prefix65066 : CountPrefix 65066 6500 5962344 :=
  countPrefix_step (d := 45) (l := 1022) prefix64554 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

theorem countPrefix65536 : CountPrefix 65536 6542 6005310 :=
  countPrefix_step (d := 42) (l := 1023) prefix65066 (by decide) (by decide) (by decide)
    (by rw [mask_value]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

end LegendreP2.Primes
