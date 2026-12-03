import SmoothPrices.S8HybridBoth
import Wheel.Shelves.U2To293
namespace ClosedCusp.SparseHybrid
open LegendreP2.Skeleton LegendreP2.Proofs
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25.WheelTables H25.WheelTables.QuotientTable K1Next.SmoothPrices.SparseWheel
def stage197 := useEven (push h193 197) ShelfU2.value197
theorem stage197_valid : Valid stage197 := useEven_valid (push_valid h193_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid197
def stage199 := useEven (push stage197 199) ShelfU2.value199
theorem stage199_valid : Valid stage199 := useEven_valid (push_valid stage197_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid199
def stage211 := useEven (push stage199 211) ShelfU2.value211
theorem stage211_valid : Valid stage211 := useEven_valid (push_valid stage199_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid211
def stage223 := useEven (push stage211 223) ShelfU2.value223
theorem stage223_valid : Valid stage223 := useEven_valid (push_valid stage211_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid223
def stage227 := useEven (push stage223 227) ShelfU2.value227
theorem stage227_valid : Valid stage227 := useEven_valid (push_valid stage223_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid227
def stage229 := useEven (push stage227 229) ShelfU2.value229
theorem stage229_valid : Valid stage229 := useEven_valid (push_valid stage227_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid229
def stage233 := useEven (push stage229 233) ShelfU2.value233
theorem stage233_valid : Valid stage233 := useEven_valid (push_valid stage229_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid233
def stage239 := useEven (push stage233 239) ShelfU2.value239
theorem stage239_valid : Valid stage239 := useEven_valid (push_valid stage233_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid239
def stage241 := useEven (push stage239 241) ShelfU2.value241
theorem stage241_valid : Valid stage241 := useEven_valid (push_valid stage239_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid241
def stage251 := useEven (push stage241 251) ShelfU2.value251
theorem stage251_valid : Valid stage251 := useEven_valid (push_valid stage241_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid251
def stage257 := useEven (push stage251 257) ShelfU2.value257
theorem stage257_valid : Valid stage257 := useEven_valid (push_valid stage251_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid257
def stage263 := useEven (push stage257 263) ShelfU2.value263
theorem stage263_valid : Valid stage263 := useEven_valid (push_valid stage257_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid263
def stage269 := useEven (push stage263 269) ShelfU2.value269
theorem stage269_valid : Valid stage269 := useEven_valid (push_valid stage263_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid269
def stage271 := useEven (push stage269 271) ShelfU2.value271
theorem stage271_valid : Valid stage271 := useEven_valid (push_valid stage269_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid271
def stage277 := useEven (push stage271 277) ShelfU2.value277
theorem stage277_valid : Valid stage277 := useEven_valid (push_valid stage271_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid277
def stage281 := useEven (push stage277 281) ShelfU2.value281
theorem stage281_valid : Valid stage281 := useEven_valid (push_valid stage277_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid281
def stage283 := useEven (push stage281 283) ShelfU2.value283
theorem stage283_valid : Valid stage283 := useEven_valid (push_valid stage281_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid283
def stage293 := useEven (push stage283 293) ShelfU2.value293
theorem stage293_valid : Valid stage293 := useEven_valid (push_valid stage283_valid (by decide +kernel) (by decide +kernel)) ShelfU2.valid293
theorem caps293 (P : PrimeTail) (eq : stage293.modulus=P.wheel.period) (qs : List (ℕ×ℕ))
    (h : qs.all (affordable stage293 P)=true) : P.wheel.CapTable qs := eitherCaps stage293_valid P eq qs h
#print axioms caps293
end
end ClosedCusp.SparseHybrid
