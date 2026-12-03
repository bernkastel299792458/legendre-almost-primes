import LegendreP2.Proofs.H27a.FastWheelData

/-! S8 and S7. Verify the rounded wheel prices using exact rational arithmetic. -/
namespace LegendreP2.Proofs.H27a

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

#time private theorem part0 : ∀ j : Fin 64, wheel16Check (0+j.val) = true := by
  decide +kernel

#time private theorem part1 : ∀ j : Fin 64, wheel16Check (64+j.val) = true := by
  decide +kernel

#time private theorem part2 : ∀ j : Fin 64, wheel16Check (128+j.val) = true := by
  decide +kernel

#time private theorem part3 : ∀ j : Fin 64, wheel16Check (192+j.val) = true := by
  decide +kernel

#time private theorem part4 : ∀ j : Fin 64, wheel16Check (256+j.val) = true := by
  decide +kernel

#time private theorem part5 : ∀ j : Fin 64, wheel16Check (320+j.val) = true := by
  decide +kernel

#time private theorem part6 : ∀ j : Fin 64, wheel16Check (384+j.val) = true := by
  decide +kernel

#time private theorem part7 : ∀ j : Fin 64, wheel16Check (448+j.val) = true := by
  decide +kernel

#time private theorem part8 : ∀ j : Fin 64, wheel16Check (512+j.val) = true := by
  decide +kernel

#time private theorem part9 : ∀ j : Fin 64, wheel16Check (576+j.val) = true := by
  decide +kernel

#time private theorem part10 : ∀ j : Fin 64, wheel16Check (640+j.val) = true := by
  decide +kernel

#time private theorem part11 : ∀ j : Fin 64, wheel16Check (704+j.val) = true := by
  decide +kernel

#time private theorem part12 : ∀ j : Fin 64, wheel16Check (768+j.val) = true := by
  decide +kernel

#time private theorem part13 : ∀ j : Fin 64, wheel16Check (832+j.val) = true := by
  decide +kernel

#time private theorem part14 : ∀ j : Fin 64, wheel16Check (896+j.val) = true := by
  decide +kernel

#time private theorem part15 : ∀ j : Fin 64, wheel16Check (960+j.val) = true := by
  decide +kernel

#time private theorem part16 : ∀ j : Fin 64, wheel16Check (1024+j.val) = true := by
  decide +kernel

#time private theorem part17 : ∀ j : Fin 64, wheel16Check (1088+j.val) = true := by
  decide +kernel

#time private theorem part18 : ∀ j : Fin 64, wheel16Check (1152+j.val) = true := by
  decide +kernel

#time private theorem part19 : ∀ j : Fin 64, wheel16Check (1216+j.val) = true := by
  decide +kernel

#time private theorem part20 : ∀ j : Fin 64, wheel16Check (1280+j.val) = true := by
  decide +kernel

#time private theorem part21 : ∀ j : Fin 64, wheel16Check (1344+j.val) = true := by
  decide +kernel

#time private theorem part22 : ∀ j : Fin 64, wheel16Check (1408+j.val) = true := by
  decide +kernel

#time private theorem part23 : ∀ j : Fin 64, wheel16Check (1472+j.val) = true := by
  decide +kernel

#time private theorem part24 : ∀ j : Fin 64, wheel16Check (1536+j.val) = true := by
  decide +kernel

#time private theorem part25 : ∀ j : Fin 64, wheel16Check (1600+j.val) = true := by
  decide +kernel

#time private theorem part26 : ∀ j : Fin 64, wheel16Check (1664+j.val) = true := by
  decide +kernel

#time private theorem part27 : ∀ j : Fin 64, wheel16Check (1728+j.val) = true := by
  decide +kernel

#time private theorem part28 : ∀ j : Fin 64, wheel16Check (1792+j.val) = true := by
  decide +kernel

#time private theorem part29 : ∀ j : Fin 64, wheel16Check (1856+j.val) = true := by
  decide +kernel

#time private theorem part30 : ∀ j : Fin 64, wheel16Check (1920+j.val) = true := by
  decide +kernel

#time private theorem part31 : ∀ j : Fin 64, wheel16Check (1984+j.val) = true := by
  decide +kernel

#time private theorem part32 : ∀ j : Fin 64, wheel16Check (2048+j.val) = true := by
  decide +kernel

#time private theorem part33 : ∀ j : Fin 64, wheel16Check (2112+j.val) = true := by
  decide +kernel

#time private theorem part34 : ∀ j : Fin 64, wheel16Check (2176+j.val) = true := by
  decide +kernel

#time private theorem part35 : ∀ j : Fin 64, wheel16Check (2240+j.val) = true := by
  decide +kernel

#time private theorem part36 : ∀ j : Fin 64, wheel16Check (2304+j.val) = true := by
  decide +kernel

#time private theorem part37 : ∀ j : Fin 64, wheel16Check (2368+j.val) = true := by
  decide +kernel

private theorem parts : ∀ i : Fin 38, ∀ j : Fin 64,
    wheel16Check (64*i.val+j.val) = true
  | ⟨0,_⟩ => part0
  | ⟨1,_⟩ => part1
  | ⟨2,_⟩ => part2
  | ⟨3,_⟩ => part3
  | ⟨4,_⟩ => part4
  | ⟨5,_⟩ => part5
  | ⟨6,_⟩ => part6
  | ⟨7,_⟩ => part7
  | ⟨8,_⟩ => part8
  | ⟨9,_⟩ => part9
  | ⟨10,_⟩ => part10
  | ⟨11,_⟩ => part11
  | ⟨12,_⟩ => part12
  | ⟨13,_⟩ => part13
  | ⟨14,_⟩ => part14
  | ⟨15,_⟩ => part15
  | ⟨16,_⟩ => part16
  | ⟨17,_⟩ => part17
  | ⟨18,_⟩ => part18
  | ⟨19,_⟩ => part19
  | ⟨20,_⟩ => part20
  | ⟨21,_⟩ => part21
  | ⟨22,_⟩ => part22
  | ⟨23,_⟩ => part23
  | ⟨24,_⟩ => part24
  | ⟨25,_⟩ => part25
  | ⟨26,_⟩ => part26
  | ⟨27,_⟩ => part27
  | ⟨28,_⟩ => part28
  | ⟨29,_⟩ => part29
  | ⟨30,_⟩ => part30
  | ⟨31,_⟩ => part31
  | ⟨32,_⟩ => part32
  | ⟨33,_⟩ => part33
  | ⟨34,_⟩ => part34
  | ⟨35,_⟩ => part35
  | ⟨36,_⟩ => part36
  | ⟨37,_⟩ => part37
  | ⟨i+38,hi⟩ => by omega

theorem wheel16_sound (k : ℕ) (hk : 144 ≤ k ∧ k < 2576) :
    wheelCost ((k:ℚ)/16) ≤ wheel16 k := by
  let i := (k-144)/64
  let j := (k-144)%64
  have h := parts ⟨i,by dsimp [i]; omega⟩ ⟨j,by dsimp [j]; omega⟩
  change wheel16Check (64*i+j) = true at h
  change decide (wheelCost (((144+(64*i+j):ℕ):ℚ)/16) ≤ wheel16 (144+(64*i+j))) = true at h
  have he : 144+(64*i+j) = k := by dsimp [i,j]; omega
  rw [he] at h
  exact of_decide_eq_true h

end LegendreP2.Proofs.H27a
