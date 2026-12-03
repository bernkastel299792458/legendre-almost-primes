import FreqTiles
namespace K1Next.Wide.Tiles
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 Finset
noncomputable section
theorem through (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (ha : r.Admissible) (deg : r.DegreeOK)
    (job : BlockJob) (lev cut h : ℚ) (tiles : List Tile)
    (cover : coversSlabs (fun t:Tile=>t.data.loL) (fun t=>t.data.hiL) r.lo h tiles=true)
    (checked : ∀ t∈tiles,geometry r job lev cut t=true ∧ fees t=true ∧
      ∀ p, ∑ k∈Icc 1 t.price.order, gridTerm p t.price.order k ≤ (t.data.moment p:ℝ))
    (n : ℕ) (hn : 1≤n) (hc : r.Contains (logX n)) (upper : logX n≤(h:ℝ)) :
    job.model.paysOscillation r n job.block := by
  obtain ⟨t,mem,l,u⟩ := coversSlabs_sound _ _ _ _ _ cover _ hc.1 upper
  obtain ⟨g,f,m⟩ := checked t mem
  exact atWindow pe r ha deg job lev cut t g f m n hn hc l u
#print axioms through
end
end K1Next.Wide.Tiles
