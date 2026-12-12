import HSBridge.GeneralAssembly
import HSBridge.AnalyticNSS
import FCSolution

/-! Native 4.35 bridge. This is the desk signature, spelled out because the
published Formal Conjectures checkout is pinned to a different toolchain. -/
namespace HSBridge

theorem general_hilbert_smith {G : Type*} [Group G] [TopologicalSpace G]
    {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MulAction G X] [ContinuousSMul G X] [FaithfulSMul G X] :
    AdmitsLieGroupStructure G :=
  hilbertSmith_of_small_inputs (G := G) (X := X) (n := n) OMA.HSReplay.H3 HSFormal.Lemma7.compactTorsionFreeContainsPadic
    (by
      intro n X _ _ _ _ _ p _ _ _
      exact Hilbert5.hilbert_smith_padic_formulation.variants.second_countable (n := n) (X := X) p)

#print axioms general_hilbert_smith
end HSBridge
