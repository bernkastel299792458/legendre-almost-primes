import ThinLow163Plan
import MovingCore
import S8.S8RawGeometry
namespace ClosedCusp.ThinLow163Group1872
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 350000
set_option Elab.async false
open ThinLow163Plan
private def v1872 : MovingRadius.Cert := ⟨859,1,244,(0)⟩
theorem paid1872 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob row job h1872 :=
  MovingRadius.job pe v1872 row job h1872 165 rfl rfl (S8RowBasis.geometry 9).1 (S8RowBasis.geometry 9).2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def v1876 : MovingRadius.Cert := ⟨797,1,244,(-1/50)⟩
theorem paid1876 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob row job h1876 :=
  MovingRadius.job pe v1876 row job h1876 165 rfl rfl (S8RowBasis.geometry 9).1 (S8RowBasis.geometry 9).2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def v1880 : MovingRadius.Cert := ⟨754,1,244,(-1/50)⟩
theorem paid1880 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob row job h1880 :=
  MovingRadius.job pe v1880 row job h1880 165 rfl rfl (S8RowBasis.geometry 9).1 (S8RowBasis.geometry 9).2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def v1884 : MovingRadius.Cert := ⟨713,1,244,(-1/50)⟩
theorem paid1884 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob row job h1884 :=
  MovingRadius.job pe v1884 row job h1884 165 rfl rfl (S8RowBasis.geometry 9).1 (S8RowBasis.geometry 9).2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def v1888 : MovingRadius.Cert := ⟨662,1,244,(-1/25)⟩
theorem paid1888 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob row job h1888 :=
  MovingRadius.job pe v1888 row job h1888 165 rfl rfl (S8RowBasis.geometry 9).1 (S8RowBasis.geometry 9).2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def v1892 : MovingRadius.Cert := ⟨626,1,244,(-1/25)⟩
theorem paid1892 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob row job h1892 :=
  MovingRadius.job pe v1892 row job h1892 165 rfl rfl (S8RowBasis.geometry 9).1 (S8RowBasis.geometry 9).2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def v1896 : MovingRadius.Cert := ⟨592,1,244,(-1/25)⟩
theorem paid1896 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob row job h1896 :=
  MovingRadius.job pe v1896 row job h1896 165 rfl rfl (S8RowBasis.geometry 9).1 (S8RowBasis.geometry 9).2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def v1900 : MovingRadius.Cert := ⟨550,1,244,(-3/50)⟩
theorem paid1900 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob row job h1900 :=
  MovingRadius.job pe v1900 row job h1900 165 rfl rfl (S8RowBasis.geometry 9).1 (S8RowBasis.geometry 9).2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈part1872) : PrimeHeightJob row job s := by
  simp only [part1872,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact paid1872 pe
  · exact paid1876 pe
  · exact paid1880 pe
  · exact paid1884 pe
  · exact paid1888 pe
  · exact paid1892 pe
  · exact paid1896 pe
  · exact paid1900 pe
#print axioms paid
end ClosedCusp.ThinLow163Group1872
