import Weighted30B00
import Weighted30B01
import Weighted30B02
import Weighted30B03
import Weighted30B04
import Weighted30B05
import Weighted30B06
import Weighted30B07
import Weighted30B08
import Weighted30B09
import Weighted30B10
import WeightedPilot
import PairJoin30
namespace S9Pairs.WeightedRow30
open LegendreP2.Skeleton LegendreP2.Proofs.H25 LegendreP2.Proofs.G25
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option Elab.async false
def entries : List {j : ℕ // PaidIndex 29 j} := [
  ⟨166,paid166⟩,
  ⟨167,paid167⟩,
  ⟨168,paid168⟩,
  ⟨169,paid169⟩,
  ⟨170,paid170⟩,
  ⟨171,paid171⟩,
  ⟨172,paid172⟩,
  ⟨173,paid173⟩,
  ⟨174,paid174⟩,
  ⟨175,paid175⟩,
  ⟨176,paid176⟩,
  ⟨177,paid177⟩,
  ⟨178,paid178⟩,
  ⟨179,paid179⟩,
  ⟨180,paid180⟩,
  ⟨181,paid181⟩,
  ⟨182,paid182⟩,
  ⟨183,paid183⟩,
  ⟨184,paid184⟩,
  ⟨185,paid185⟩,
  ⟨186,paid186⟩,
  ⟨187,paid187⟩,
  ⟨188,paid188⟩,
  ⟨189,paid189⟩,
  ⟨190,paid190⟩,
  ⟨191,paid191⟩,
  ⟨192,paid192⟩,
  ⟨193,paid193⟩,
  ⟨194,paid194⟩,
  ⟨195,paid195⟩,
  ⟨196,paid196⟩,
  ⟨197,paid197⟩,
  ⟨198,paid198⟩,
  ⟨199,paid199⟩,
  ⟨200,paid200⟩,
  ⟨201,paid201⟩,
  ⟨202,paid202⟩,
  ⟨203,paid203⟩,
  ⟨204,paid204⟩,
  ⟨205,paid205⟩,
  ⟨206,paid206⟩,
  ⟨207,paid207⟩,
  ⟨208,paid208⟩,
  ⟨209,paid209⟩,
  ⟨210,paid210⟩,
  ⟨211,paid211⟩,
  ⟨212,paid212⟩,
  ⟨213,paid213⟩,
  ⟨214,paid214⟩,
  ⟨215,paid215⟩,
  ⟨216,paid216⟩,
  ⟨217,paid217⟩,
  ⟨218,paid218⟩,
  ⟨219,paid219⟩,
  ⟨220,paid220⟩,
  ⟨221,paid221⟩,
  ⟨222,paid222⟩,
  ⟨223,paid223⟩,
  ⟨224,paid224⟩,
  ⟨225,paid225⟩,
  ⟨226,paid226⟩,
  ⟨227,paid227⟩,
  ⟨228,paid228⟩,
  ⟨229,paid229⟩,
  ⟨230,paid230⟩,
  ⟨231,paid231⟩,
  ⟨232,paid232⟩,
  ⟨233,paid233⟩,
  ⟨234,paid234⟩,
  ⟨235,paid235⟩,
  ⟨236,paid236⟩,
  ⟨237,paid237⟩,
  ⟨238,paid238⟩,
  ⟨239,paid239⟩,
  ⟨240,paid240⟩,
  ⟨241,paid241⟩,
  ⟨242,paid242⟩,
  ⟨243,paid243⟩,
  ⟨244,paid244⟩,
  ⟨245,paid245⟩,
  ⟨246,paid246⟩,
  ⟨247,paid247⟩,
  ⟨248,paid248⟩,
  ⟨249,paid249⟩,
  ⟨250,paid250⟩,
  ⟨251,paid251⟩,
  ⟨252,paid252⟩,
  ⟨253,paid253⟩,
  ⟨254,paid254⟩,
  ⟨255,paid255⟩,
  ⟨256,paid256⟩,
  ⟨257,paid257⟩,
  ⟨258,paid258⟩,
  ⟨259,paid259⟩,
  ⟨260,paid260⟩,
  ⟨261,paid261⟩,
  ⟨262,paid262⟩,
  ⟨263,paid263⟩,
  ⟨264,paid264⟩,
  ⟨265,paid265⟩,
  ⟨266,paid266⟩,
  ⟨267,paid267⟩,
  ⟨268,paid268⟩,
  ⟨269,paid269⟩,
  ⟨272,paid272⟩,
  ⟨273,paid273⟩]
def slots := entries.map Subtype.val
theorem paid (j : ℕ) (hj : j ∈ slots) : PaidIndex 29 j := by
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp hj
  exact eq ▸ x.property
theorem prices : slots.all (fun j => decide (j < (packedRow 29).codes.length ∧ (rowStep 29 ((packedRow 29).codes[j]!)).height ≤ RevisedRow30.heights[j]!)) = true := by decide +kernel
theorem paidRevised (j : ℕ) (hj : j ∈ slots) : Repriced.WindowPrice 29 RevisedRow30.heights j := by
  have h := of_decide_eq_true (List.all_eq_true.mp prices j hj)
  exact Repriced.oldPrice _ _ _ h.1 h.2 (paid j hj)
def combined := S9Pairs.Row30.slots ++ slots
theorem combinedDistinct : combined.Nodup := by decide +kernel
theorem combinedSize : combined.length = 120 := by decide +kernel
theorem combinedRevised (j : ℕ) (hj : j ∈ combined) : Repriced.WindowPrice 29 RevisedRow30.heights j := by
  rcases List.mem_append.mp hj with h | h
  · exact S9Pairs.Row30.paidRevised j h
  · exact paidRevised j h
#print axioms paid
#print axioms paidRevised
#print axioms combinedRevised
#print axioms combinedDistinct
end S9Pairs.WeightedRow30
