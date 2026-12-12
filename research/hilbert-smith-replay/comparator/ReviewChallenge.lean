import FormalConjecturesForMathlib.Geometry.Manifold.LieGroupPresentation

namespace Hilbert5

variable {G : Type*} [Group G] [TopologicalSpace G] {n : ℕ}

theorem hilbert_smith_conjecture {X : Type*}
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MulAction G X] [ContinuousSMul G X] [FaithfulSMul G X] :
    AdmitsLieGroupStructure G := by
  sorry

end Hilbert5
