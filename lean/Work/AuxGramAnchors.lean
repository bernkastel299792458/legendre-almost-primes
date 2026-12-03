import SmallGramQuote
namespace ClosedCusp.AuxGramAnchors
open LegendreP2.Skeleton LegendreP2.Proofs Finset
set_option maxHeartbeats 0
set_option maxRecDepth 250000
set_option Elab.async false

namespace A4096B193
private def ps2 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191]
private def ps1 := 3 :: ps2
private def ps0 := 2 :: ps1
private theorem w2n1 : 2893177366 ≤ K3.walk 4096 1000000000 ps2 1 1 := by decide +kernel
private theorem w2n3 : 1382202760 ≤ K3.walk 4096 1000000000 ps2 3 2 := by decide +kernel
private theorem w1n1 : 4275380126 ≤ K3.walk 4096 1000000000 ps1 1 1 :=
  (Nat.add_le_add w2n1 w2n3).trans_eq
    (K3.walk_cons_lt 4096 1000000000 3 ps2 1 1 (by decide)).symm
private theorem w2n2 : 2815801076 ≤ K3.walk 4096 1000000000 ps2 2 1 := by decide +kernel
private theorem w2n6 : 1322338070 ≤ K3.walk 4096 1000000000 ps2 6 2 := by decide +kernel
private theorem w1n2 : 4138139146 ≤ K3.walk 4096 1000000000 ps1 2 1 :=
  (Nat.add_le_add w2n2 w2n6).trans_eq
    (K3.walk_cons_lt 4096 1000000000 3 ps2 2 1 (by decide)).symm
private theorem w0n1 : 8413519272 ≤ K3.walk 4096 1000000000 ps0 1 1 :=
  (Nat.add_le_add w1n1 w1n2).trans_eq
    (K3.walk_cons_lt 4096 1000000000 2 ps1 1 1 (by decide)).symm
private theorem list_eq : K3.Primes.P.take 43=ps0 := by decide +kernel
theorem bound : ((10516899/1250000:ℚ):ℝ) ≤ gram (gramSupport (4096:ℝ) 193) := by
  have small : ∀ p ∈ K3.Primes.P.take 43, p < 193 := by
    intro p hp; exact of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
      (K3.Primes.P.take 43).all (fun v => decide (v < 193))=true) p hp)
  apply S8SmallGram.restrictedWalk 4096 193 1000000000 (K3.Primes.P.take 43)
    (fun p hp => K3.Primes.P_prime p (List.mem_of_mem_take hp))
    (K3.Primes.P_sorted.sublist (List.take_sublist _ _)) small (by decide) (by decide) (10516899/1250000:ℚ)
  · calc (10516899/1250000:ℚ)*1000000000 ≤ 8413519272 := by decide +kernel
         _ ≤ (K3.walk 4096 1000000000 ps0 1 1:ℚ) := by exact_mod_cast w0n1
         _ = _ := congrArg (fun xs => (K3.walk 4096 1000000000 xs 1 1:ℚ)) list_eq.symm
#print axioms bound
end A4096B193

namespace A4096B313
private def ps2 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311]
private def ps1 := 3 :: ps2
private def ps0 := 2 :: ps1
private theorem w2n1 : 3034411474 ≤ K3.walk 4096 1000000000 ps2 1 1 := by decide +kernel
private theorem w2n3 : 1433763109 ≤ K3.walk 4096 1000000000 ps2 3 2 := by decide +kernel
private theorem w1n1 : 4468174583 ≤ K3.walk 4096 1000000000 ps1 1 1 :=
  (Nat.add_le_add w2n1 w2n3).trans_eq
    (K3.walk_cons_lt 4096 1000000000 3 ps2 1 1 (by decide)).symm
private theorem w2n2 : 2935887764 ≤ K3.walk 4096 1000000000 ps2 2 1 := by decide +kernel
private theorem w2n6 : 1365305045 ≤ K3.walk 4096 1000000000 ps2 6 2 := by decide +kernel
private theorem w1n2 : 4301192809 ≤ K3.walk 4096 1000000000 ps1 2 1 :=
  (Nat.add_le_add w2n2 w2n6).trans_eq
    (K3.walk_cons_lt 4096 1000000000 3 ps2 2 1 (by decide)).symm
private theorem w0n1 : 8769367392 ≤ K3.walk 4096 1000000000 ps0 1 1 :=
  (Nat.add_le_add w1n1 w1n2).trans_eq
    (K3.walk_cons_lt 4096 1000000000 2 ps1 1 1 (by decide)).symm
private theorem list_eq : K3.Primes.P.take 64=ps0 := by decide +kernel
theorem bound : ((87693673/10000000:ℚ):ℝ) ≤ gram (gramSupport (4096:ℝ) 313) := by
  have small : ∀ p ∈ K3.Primes.P.take 64, p < 313 := by
    intro p hp; exact of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
      (K3.Primes.P.take 64).all (fun v => decide (v < 313))=true) p hp)
  apply S8SmallGram.restrictedWalk 4096 313 1000000000 (K3.Primes.P.take 64)
    (fun p hp => K3.Primes.P_prime p (List.mem_of_mem_take hp))
    (K3.Primes.P_sorted.sublist (List.take_sublist _ _)) small (by decide) (by decide) (87693673/10000000:ℚ)
  · calc (87693673/10000000:ℚ)*1000000000 ≤ 8769367392 := by decide +kernel
         _ ≤ (K3.walk 4096 1000000000 ps0 1 1:ℚ) := by exact_mod_cast w0n1
         _ = _ := congrArg (fun xs => (K3.walk 4096 1000000000 xs 1 1:ℚ)) list_eq.symm
#print axioms bound
end A4096B313

namespace A65536B797
private def ps4 : List ℕ := [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787]
private def ps3 := 7 :: ps4
private def ps2 := 5 :: ps3
private def ps1 := 3 :: ps2
private def ps0 := 2 :: ps1
private theorem w4n1 : 2534540129 ≤ K3.walk 65536 1000000000 ps4 1 1 := by decide +kernel
private theorem w4n7 : 397053675 ≤ K3.walk 65536 1000000000 ps4 7 6 := by decide +kernel
private theorem w3n1 : 2931593804 ≤ K3.walk 65536 1000000000 ps3 1 1 :=
  (Nat.add_le_add w4n1 w4n7).trans_eq
    (K3.walk_cons_lt 65536 1000000000 7 ps4 1 1 (by decide)).symm
private theorem w4n5 : 603826150 ≤ K3.walk 65536 1000000000 ps4 5 4 := by decide +kernel
private theorem w4n35 : 91981795 ≤ K3.walk 65536 1000000000 ps4 35 24 := by decide +kernel
private theorem w3n5 : 695807945 ≤ K3.walk 65536 1000000000 ps3 5 4 :=
  (Nat.add_le_add w4n5 w4n35).trans_eq
    (K3.walk_cons_lt 65536 1000000000 7 ps4 5 4 (by decide)).symm
private theorem w2n1 : 3627401749 ≤ K3.walk 65536 1000000000 ps2 1 1 :=
  (Nat.add_le_add w3n1 w3n5).trans_eq
    (K3.walk_cons_lt 65536 1000000000 5 ps3 1 1 (by decide)).symm
private theorem w4n3 : 1229443715 ≤ K3.walk 65536 1000000000 ps4 3 2 := by decide +kernel
private theorem w4n21 : 188322072 ≤ K3.walk 65536 1000000000 ps4 21 12 := by decide +kernel
private theorem w3n3 : 1417765787 ≤ K3.walk 65536 1000000000 ps3 3 2 :=
  (Nat.add_le_add w4n3 w4n21).trans_eq
    (K3.walk_cons_lt 65536 1000000000 7 ps4 3 2 (by decide)).symm
private theorem w4n15 : 286962899 ≤ K3.walk 65536 1000000000 ps4 15 8 := by decide +kernel
private theorem w4n105 : 43216729 ≤ K3.walk 65536 1000000000 ps4 105 48 := by decide +kernel
private theorem w3n15 : 330179628 ≤ K3.walk 65536 1000000000 ps3 15 8 :=
  (Nat.add_le_add w4n15 w4n105).trans_eq
    (K3.walk_cons_lt 65536 1000000000 7 ps4 15 8 (by decide)).symm
private theorem w2n3 : 1747945415 ≤ K3.walk 65536 1000000000 ps2 3 2 :=
  (Nat.add_le_add w3n3 w3n15).trans_eq
    (K3.walk_cons_lt 65536 1000000000 5 ps3 3 2 (by decide)).symm
private theorem w1n1 : 5375347164 ≤ K3.walk 65536 1000000000 ps1 1 1 :=
  (Nat.add_le_add w2n1 w2n3).trans_eq
    (K3.walk_cons_lt 65536 1000000000 3 ps2 1 1 (by decide)).symm
private theorem w4n2 : 2489382676 ≤ K3.walk 65536 1000000000 ps4 2 1 := by decide +kernel
private theorem w4n14 : 383912203 ≤ K3.walk 65536 1000000000 ps4 14 6 := by decide +kernel
private theorem w3n2 : 2873294879 ≤ K3.walk 65536 1000000000 ps3 2 1 :=
  (Nat.add_le_add w4n2 w4n14).trans_eq
    (K3.walk_cons_lt 65536 1000000000 7 ps4 2 1 (by decide)).symm
private theorem w4n10 : 585354046 ≤ K3.walk 65536 1000000000 ps4 10 4 := by decide +kernel
private theorem w4n70 : 89339185 ≤ K3.walk 65536 1000000000 ps4 70 24 := by decide +kernel
private theorem w3n10 : 674693231 ≤ K3.walk 65536 1000000000 ps3 10 4 :=
  (Nat.add_le_add w4n10 w4n70).trans_eq
    (K3.walk_cons_lt 65536 1000000000 7 ps4 10 4 (by decide)).symm
private theorem w2n2 : 3547988110 ≤ K3.walk 65536 1000000000 ps2 2 1 :=
  (Nat.add_le_add w3n2 w3n10).trans_eq
    (K3.walk_cons_lt 65536 1000000000 5 ps3 2 1 (by decide)).symm
private theorem w4n6 : 1198816080 ≤ K3.walk 65536 1000000000 ps4 6 2 := by decide +kernel
private theorem w4n42 : 182562288 ≤ K3.walk 65536 1000000000 ps4 42 12 := by decide +kernel
private theorem w3n6 : 1381378368 ≤ K3.walk 65536 1000000000 ps3 6 2 :=
  (Nat.add_le_add w4n6 w4n42).trans_eq
    (K3.walk_cons_lt 65536 1000000000 7 ps4 6 2 (by decide)).symm
private theorem w4n30 : 277926634 ≤ K3.walk 65536 1000000000 ps4 30 8 := by decide +kernel
private theorem w4n210 : 39867836 ≤ K3.walk 65536 1000000000 ps4 210 48 := by decide +kernel
private theorem w3n30 : 317794470 ≤ K3.walk 65536 1000000000 ps3 30 8 :=
  (Nat.add_le_add w4n30 w4n210).trans_eq
    (K3.walk_cons_lt 65536 1000000000 7 ps4 30 8 (by decide)).symm
private theorem w2n6 : 1699172838 ≤ K3.walk 65536 1000000000 ps2 6 2 :=
  (Nat.add_le_add w3n6 w3n30).trans_eq
    (K3.walk_cons_lt 65536 1000000000 5 ps3 6 2 (by decide)).symm
private theorem w1n2 : 5247160948 ≤ K3.walk 65536 1000000000 ps1 2 1 :=
  (Nat.add_le_add w2n2 w2n6).trans_eq
    (K3.walk_cons_lt 65536 1000000000 3 ps2 2 1 (by decide)).symm
private theorem w0n1 : 10622508112 ≤ K3.walk 65536 1000000000 ps0 1 1 :=
  (Nat.add_le_add w1n1 w1n2).trans_eq
    (K3.walk_cons_lt 65536 1000000000 2 ps1 1 1 (by decide)).symm
private theorem list_eq : K3.Primes.P.take 138=ps0 := by decide +kernel
theorem bound : ((106225081/10000000:ℚ):ℝ) ≤ gram (gramSupport (65536:ℝ) 797) := by
  have small : ∀ p ∈ K3.Primes.P.take 138, p < 797 := by
    intro p hp; exact of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
      (K3.Primes.P.take 138).all (fun v => decide (v < 797))=true) p hp)
  apply S8SmallGram.restrictedWalk 65536 797 1000000000 (K3.Primes.P.take 138)
    (fun p hp => K3.Primes.P_prime p (List.mem_of_mem_take hp))
    (K3.Primes.P_sorted.sublist (List.take_sublist _ _)) small (by decide) (by decide) (106225081/10000000:ℚ)
  · calc (106225081/10000000:ℚ)*1000000000 ≤ 10622508112 := by decide +kernel
         _ ≤ (K3.walk 65536 1000000000 ps0 1 1:ℚ) := by exact_mod_cast w0n1
         _ = _ := congrArg (fun xs => (K3.walk 65536 1000000000 xs 1 1:ℚ)) list_eq.symm
#print axioms bound
end A65536B797

namespace A262144B313
private def ps4 : List ℕ := [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311]
private def ps3 := 7 :: ps4
private def ps2 := 5 :: ps3
private def ps1 := 3 :: ps2
private def ps0 := 2 :: ps1
private theorem w4n1 : 2314364578 ≤ K3.walk 262144 1000000000 ps4 1 1 := by decide +kernel
private theorem w4n7 : 377552849 ≤ K3.walk 262144 1000000000 ps4 7 6 := by decide +kernel
private theorem w3n1 : 2691917427 ≤ K3.walk 262144 1000000000 ps3 1 1 :=
  (Nat.add_le_add w4n1 w4n7).trans_eq
    (K3.walk_cons_lt 262144 1000000000 7 ps4 1 1 (by decide)).symm
private theorem w4n5 : 569235862 ≤ K3.walk 262144 1000000000 ps4 5 4 := by decide +kernel
private theorem w4n35 : 91050619 ≤ K3.walk 262144 1000000000 ps4 35 24 := by decide +kernel
private theorem w3n5 : 660286481 ≤ K3.walk 262144 1000000000 ps3 5 4 :=
  (Nat.add_le_add w4n5 w4n35).trans_eq
    (K3.walk_cons_lt 262144 1000000000 7 ps4 5 4 (by decide)).symm
private theorem w2n1 : 3352203908 ≤ K3.walk 262144 1000000000 ps2 1 1 :=
  (Nat.add_le_add w3n1 w3n5).trans_eq
    (K3.walk_cons_lt 262144 1000000000 5 ps3 1 1 (by decide)).symm
private theorem w4n3 : 1145566677 ≤ K3.walk 262144 1000000000 ps4 3 2 := by decide +kernel
private theorem w4n21 : 184664779 ≤ K3.walk 262144 1000000000 ps4 21 12 := by decide +kernel
private theorem w3n3 : 1330231456 ≤ K3.walk 262144 1000000000 ps3 3 2 :=
  (Nat.add_le_add w4n3 w4n21).trans_eq
    (K3.walk_cons_lt 262144 1000000000 7 ps4 3 2 (by decide)).symm
private theorem w4n15 : 279151765 ≤ K3.walk 262144 1000000000 ps4 15 8 := by decide +kernel
private theorem w4n105 : 43548976 ≤ K3.walk 262144 1000000000 ps4 105 48 := by decide +kernel
private theorem w3n15 : 322700741 ≤ K3.walk 262144 1000000000 ps3 15 8 :=
  (Nat.add_le_add w4n15 w4n105).trans_eq
    (K3.walk_cons_lt 262144 1000000000 7 ps4 15 8 (by decide)).symm
private theorem w2n3 : 1652932197 ≤ K3.walk 262144 1000000000 ps2 3 2 :=
  (Nat.add_le_add w3n3 w3n15).trans_eq
    (K3.walk_cons_lt 262144 1000000000 5 ps3 3 2 (by decide)).symm
private theorem w1n1 : 5005136105 ≤ K3.walk 262144 1000000000 ps1 1 1 :=
  (Nat.add_le_add w2n1 w2n3).trans_eq
    (K3.walk_cons_lt 262144 1000000000 3 ps2 1 1 (by decide)).symm
private theorem w4n2 : 2300231033 ≤ K3.walk 262144 1000000000 ps4 2 1 := by decide +kernel
private theorem w4n14 : 372720559 ≤ K3.walk 262144 1000000000 ps4 14 6 := by decide +kernel
private theorem w3n2 : 2672951592 ≤ K3.walk 262144 1000000000 ps3 2 1 :=
  (Nat.add_le_add w4n2 w4n14).trans_eq
    (K3.walk_cons_lt 262144 1000000000 7 ps4 2 1 (by decide)).symm
private theorem w4n10 : 562860003 ≤ K3.walk 262144 1000000000 ps4 10 4 := by decide +kernel
private theorem w4n70 : 88834152 ≤ K3.walk 262144 1000000000 ps4 70 24 := by decide +kernel
private theorem w3n10 : 651694155 ≤ K3.walk 262144 1000000000 ps3 10 4 :=
  (Nat.add_le_add w4n10 w4n70).trans_eq
    (K3.walk_cons_lt 262144 1000000000 7 ps4 10 4 (by decide)).symm
private theorem w2n2 : 3324645747 ≤ K3.walk 262144 1000000000 ps2 2 1 :=
  (Nat.add_le_add w3n2 w3n10).trans_eq
    (K3.walk_cons_lt 262144 1000000000 5 ps3 2 1 (by decide)).symm
private theorem w4n6 : 1135395912 ≤ K3.walk 262144 1000000000 ps4 6 2 := by decide +kernel
private theorem w4n42 : 181097997 ≤ K3.walk 262144 1000000000 ps4 42 12 := by decide +kernel
private theorem w3n6 : 1316493909 ≤ K3.walk 262144 1000000000 ps3 6 2 :=
  (Nat.add_le_add w4n6 w4n42).trans_eq
    (K3.walk_cons_lt 262144 1000000000 7 ps4 6 2 (by decide)).symm
private theorem w4n30 : 274386191 ≤ K3.walk 262144 1000000000 ps4 30 8 := by decide +kernel
private theorem w4n210 : 42195654 ≤ K3.walk 262144 1000000000 ps4 210 48 := by decide +kernel
private theorem w3n30 : 316581845 ≤ K3.walk 262144 1000000000 ps3 30 8 :=
  (Nat.add_le_add w4n30 w4n210).trans_eq
    (K3.walk_cons_lt 262144 1000000000 7 ps4 30 8 (by decide)).symm
private theorem w2n6 : 1633075754 ≤ K3.walk 262144 1000000000 ps2 6 2 :=
  (Nat.add_le_add w3n6 w3n30).trans_eq
    (K3.walk_cons_lt 262144 1000000000 5 ps3 6 2 (by decide)).symm
private theorem w1n2 : 4957721501 ≤ K3.walk 262144 1000000000 ps1 2 1 :=
  (Nat.add_le_add w2n2 w2n6).trans_eq
    (K3.walk_cons_lt 262144 1000000000 3 ps2 2 1 (by decide)).symm
private theorem w0n1 : 9962857606 ≤ K3.walk 262144 1000000000 ps0 1 1 :=
  (Nat.add_le_add w1n1 w1n2).trans_eq
    (K3.walk_cons_lt 262144 1000000000 2 ps1 1 1 (by decide)).symm
private theorem list_eq : K3.Primes.P.take 64=ps0 := by decide +kernel
theorem bound : ((3113393/312500:ℚ):ℝ) ≤ gram (gramSupport (262144:ℝ) 313) := by
  have small : ∀ p ∈ K3.Primes.P.take 64, p < 313 := by
    intro p hp; exact of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
      (K3.Primes.P.take 64).all (fun v => decide (v < 313))=true) p hp)
  apply S8SmallGram.restrictedWalk 262144 313 1000000000 (K3.Primes.P.take 64)
    (fun p hp => K3.Primes.P_prime p (List.mem_of_mem_take hp))
    (K3.Primes.P_sorted.sublist (List.take_sublist _ _)) small (by decide) (by decide) (3113393/312500:ℚ)
  · calc (3113393/312500:ℚ)*1000000000 ≤ 9962857606 := by decide +kernel
         _ ≤ (K3.walk 262144 1000000000 ps0 1 1:ℚ) := by exact_mod_cast w0n1
         _ = _ := congrArg (fun xs => (K3.walk 262144 1000000000 xs 1 1:ℚ)) list_eq.symm
#print axioms bound
end A262144B313

namespace A262144B797
private def ps4 : List ℕ := [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787]
private def ps3 := 7 :: ps4
private def ps2 := 5 :: ps3
private def ps1 := 3 :: ps2
private def ps0 := 2 :: ps1
private theorem w4n1 : 2604251198 ≤ K3.walk 262144 1000000000 ps4 1 1 := by decide +kernel
private theorem w4n7 : 416465946 ≤ K3.walk 262144 1000000000 ps4 7 6 := by decide +kernel
private theorem w3n1 : 3020717144 ≤ K3.walk 262144 1000000000 ps3 1 1 :=
  (Nat.add_le_add w4n1 w4n7).trans_eq
    (K3.walk_cons_lt 262144 1000000000 7 ps4 1 1 (by decide)).symm
private theorem w4n5 : 630225177 ≤ K3.walk 262144 1000000000 ps4 5 4 := by decide +kernel
private theorem w4n35 : 98206607 ≤ K3.walk 262144 1000000000 ps4 35 24 := by decide +kernel
private theorem w3n5 : 728431784 ≤ K3.walk 262144 1000000000 ps3 5 4 :=
  (Nat.add_le_add w4n5 w4n35).trans_eq
    (K3.walk_cons_lt 262144 1000000000 7 ps4 5 4 (by decide)).symm
private theorem w2n1 : 3749148928 ≤ K3.walk 262144 1000000000 ps2 1 1 :=
  (Nat.add_le_add w3n1 w3n5).trans_eq
    (K3.walk_cons_lt 262144 1000000000 5 ps3 1 1 (by decide)).symm
private theorem w4n3 : 1275546874 ≤ K3.walk 262144 1000000000 ps4 3 2 := by decide +kernel
private theorem w4n21 : 200876051 ≤ K3.walk 262144 1000000000 ps4 21 12 := by decide +kernel
private theorem w3n3 : 1476422925 ≤ K3.walk 262144 1000000000 ps3 3 2 :=
  (Nat.add_le_add w4n3 w4n21).trans_eq
    (K3.walk_cons_lt 262144 1000000000 7 ps4 3 2 (by decide)).symm
private theorem w4n15 : 305057871 ≤ K3.walk 262144 1000000000 ps4 15 8 := by decide +kernel
private theorem w4n105 : 46577668 ≤ K3.walk 262144 1000000000 ps4 105 48 := by decide +kernel
private theorem w3n15 : 351635539 ≤ K3.walk 262144 1000000000 ps3 15 8 :=
  (Nat.add_le_add w4n15 w4n105).trans_eq
    (K3.walk_cons_lt 262144 1000000000 7 ps4 15 8 (by decide)).symm
private theorem w2n3 : 1828058464 ≤ K3.walk 262144 1000000000 ps2 3 2 :=
  (Nat.add_le_add w3n3 w3n15).trans_eq
    (K3.walk_cons_lt 262144 1000000000 5 ps3 3 2 (by decide)).symm
private theorem w1n1 : 5577207392 ≤ K3.walk 262144 1000000000 ps1 1 1 :=
  (Nat.add_le_add w2n1 w2n3).trans_eq
    (K3.walk_cons_lt 262144 1000000000 3 ps2 1 1 (by decide)).symm
private theorem w4n2 : 2572803321 ≤ K3.walk 262144 1000000000 ps4 2 1 := by decide +kernel
private theorem w4n14 : 407689106 ≤ K3.walk 262144 1000000000 ps4 14 6 := by decide +kernel
private theorem w3n2 : 2980492427 ≤ K3.walk 262144 1000000000 ps3 2 1 :=
  (Nat.add_le_add w4n2 w4n14).trans_eq
    (K3.walk_cons_lt 262144 1000000000 7 ps4 2 1 (by decide)).symm
private theorem w4n10 : 618226710 ≤ K3.walk 262144 1000000000 ps4 10 4 := by decide +kernel
private theorem w4n70 : 94943141 ≤ K3.walk 262144 1000000000 ps4 70 24 := by decide +kernel
private theorem w3n10 : 713169851 ≤ K3.walk 262144 1000000000 ps3 10 4 :=
  (Nat.add_le_add w4n10 w4n70).trans_eq
    (K3.walk_cons_lt 262144 1000000000 7 ps4 10 4 (by decide)).symm
private theorem w2n2 : 3693662278 ≤ K3.walk 262144 1000000000 ps2 2 1 :=
  (Nat.add_le_add w3n2 w3n10).trans_eq
    (K3.walk_cons_lt 262144 1000000000 5 ps3 2 1 (by decide)).symm
private theorem w4n6 : 1254468404 ≤ K3.walk 262144 1000000000 ps4 6 2 := by decide +kernel
private theorem w4n42 : 194648712 ≤ K3.walk 262144 1000000000 ps4 42 12 := by decide +kernel
private theorem w3n6 : 1449117116 ≤ K3.walk 262144 1000000000 ps3 6 2 :=
  (Nat.add_le_add w4n6 w4n42).trans_eq
    (K3.walk_cons_lt 262144 1000000000 7 ps4 6 2 (by decide)).symm
private theorem w4n30 : 296900962 ≤ K3.walk 262144 1000000000 ps4 30 8 := by decide +kernel
private theorem w4n210 : 45224346 ≤ K3.walk 262144 1000000000 ps4 210 48 := by decide +kernel
private theorem w3n30 : 342125308 ≤ K3.walk 262144 1000000000 ps3 30 8 :=
  (Nat.add_le_add w4n30 w4n210).trans_eq
    (K3.walk_cons_lt 262144 1000000000 7 ps4 30 8 (by decide)).symm
private theorem w2n6 : 1791242424 ≤ K3.walk 262144 1000000000 ps2 6 2 :=
  (Nat.add_le_add w3n6 w3n30).trans_eq
    (K3.walk_cons_lt 262144 1000000000 5 ps3 6 2 (by decide)).symm
private theorem w1n2 : 5484904702 ≤ K3.walk 262144 1000000000 ps1 2 1 :=
  (Nat.add_le_add w2n2 w2n6).trans_eq
    (K3.walk_cons_lt 262144 1000000000 3 ps2 2 1 (by decide)).symm
private theorem w0n1 : 11062112094 ≤ K3.walk 262144 1000000000 ps0 1 1 :=
  (Nat.add_le_add w1n1 w1n2).trans_eq
    (K3.walk_cons_lt 262144 1000000000 2 ps1 1 1 (by decide)).symm
private theorem list_eq : K3.Primes.P.take 138=ps0 := by decide +kernel
theorem bound : ((345691/31250:ℚ):ℝ) ≤ gram (gramSupport (262144:ℝ) 797) := by
  have small : ∀ p ∈ K3.Primes.P.take 138, p < 797 := by
    intro p hp; exact of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
      (K3.Primes.P.take 138).all (fun v => decide (v < 797))=true) p hp)
  apply S8SmallGram.restrictedWalk 262144 797 1000000000 (K3.Primes.P.take 138)
    (fun p hp => K3.Primes.P_prime p (List.mem_of_mem_take hp))
    (K3.Primes.P_sorted.sublist (List.take_sublist _ _)) small (by decide) (by decide) (345691/31250:ℚ)
  · calc (345691/31250:ℚ)*1000000000 ≤ 11062112094 := by decide +kernel
         _ ≤ (K3.walk 262144 1000000000 ps0 1 1:ℚ) := by exact_mod_cast w0n1
         _ = _ := congrArg (fun xs => (K3.walk 262144 1000000000 xs 1 1:ℚ)) list_eq.symm
#print axioms bound
end A262144B797

private def accept (R C : ℕ) (g : ℚ) (s : SecondaryGram.Quote) (limit : ℕ) : Bool :=
  decide (R ≤ s.radius ∧ C ≤ s.cut ∧ s.cut ≤ limit ∧ 0 < s.floor ∧ s.floor ≤ g)

private theorem mono {a b c d : ℝ} (ab : a ≤ b) (cd : c ≤ d) :
    gram (gramSupport a c) ≤ gram (gramSupport b d) := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro v hv
  simp only [gramSupport,mem_filter,mem_range,Nat.lt_ceil] at hv ⊢
  exact ⟨hv.1.trans_le ab,hv.2.1,hv.2.2.1,fun p pp => (hv.2.2.2 p pp).trans_le cd⟩

private theorem accept_sound {R C limit : ℕ} {g : ℚ} {s : SecondaryGram.Quote}
    (two : 2 ≤ R) (known : (g:ℝ) ≤ gram (gramSupport (R:ℝ) C)) (ok : accept R C g s limit=true) :
    2 ≤ s.radius ∧ s.cut ≤ limit ∧ 0 < s.floor ∧ (s.floor:ℝ) ≤ gram (gramSupport (s.radius:ℝ) s.cut) := by
  obtain ⟨rr,cc,bb,gp,fs⟩ := of_decide_eq_true ok
  refine ⟨two.trans rr,bb,gp,?_⟩
  exact ((Rat.cast_le (K:=ℝ)).mpr fs).trans (known.trans (mono (Nat.cast_le.mpr rr) (Nat.cast_le.mpr cc)))

def check (s : SecondaryGram.Quote) (limit k : ℕ) : Bool :=
  (accept 4096 193 (10516899/1250000) s limit || (accept 4096 313 (87693673/10000000) s limit || (accept 65536 797 (106225081/10000000) s limit || (accept 262144 313 (3113393/312500) s limit || (accept 262144 797 (345691/31250) s limit || S8SmallGram.check s limit k)))))

theorem sound {s : SecondaryGram.Quote} {limit k : ℕ} (pe : LegendreInputs.PrimeEstimates)
    (ok : check s limit k=true) :
    2 ≤ s.radius ∧ s.cut ≤ limit ∧ 0 < s.floor ∧ (s.floor:ℝ) ≤ gram (gramSupport (s.radius:ℝ) s.cut) := by
  simp only [check,Bool.or_eq_true] at ok
  rcases ok with h | h | h | h | h | h
  · exact accept_sound (by decide) A4096B193.bound h
  · exact accept_sound (by decide) A4096B313.bound h
  · exact accept_sound (by decide) A65536B797.bound h
  · exact accept_sound (by decide) A262144B313.bound h
  · exact accept_sound (by decide) A262144B797.bound h
  · exact S8SmallGram.sound pe h
#print axioms sound
end ClosedCusp.AuxGramAnchors
