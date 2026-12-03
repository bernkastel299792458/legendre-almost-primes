import S9High.Raised29Good
import S9High.Raised30Good
import S9High.Raised31Good
import S9High.Frozen32Good
import S9High.Raised33Good
import S9High.Raised34Good
import S9High.Raised35Good
import S9High.Raised36Good
import S9High.Raised37Good
import S9High.Raised38Good
namespace S9Completed
structure Row where
  i : Fin 38
  good : LegendreInputs.PrimeEstimates → Extension.RowGoal i

def rows : List Row := [
  ⟨28,S9Reprice.Row29.good⟩,
  ⟨29,S9Reprice.Row30.good⟩,
  ⟨30,S9Reprice.Row31.good⟩,
  ⟨31,S9FrozenTable.Row32.good⟩,
  ⟨32,S9Reprice.Row33.good⟩,
  ⟨33,S9Reprice.Row34.good⟩,
  ⟨34,S9Reprice.Row35.good⟩,
  ⟨35,S9Reprice.Row36.good⟩,
  ⟨36,S9Reprice.Row37.good⟩,
  ⟨37,S9Reprice.Row38.good⟩]
def covered (i : Fin 38) : Prop := i ∈ rows.map Row.i

theorem row (pe : LegendreInputs.PrimeEstimates) (i : Fin 38) (h : covered i) : Extension.RowGoal i := by
  obtain ⟨r,_,eq⟩ := List.mem_map.mp h
  exact eq ▸ r.good pe
#print axioms row
end S9Completed
