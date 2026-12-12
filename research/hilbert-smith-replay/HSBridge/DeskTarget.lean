import HSBridge.VerifiedInputs

/-! Exact declaration signature copied from Formal Conjectures at
9097e2f90e66d2f6244209cb1c07f7120d17ec53. The result is checked on the native
4.35.0-rc3 stack rather than presented as a desk 4.33.1 submission. -/

namespace Hilbert5

variable {G : Type*} [Group G] [TopologicalSpace G] {n : ℕ}

theorem hilbert_smith_conjecture {X : Type*}
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MulAction G X] [ContinuousSMul G X] [FaithfulSMul G X] :
    AdmitsLieGroupStructure G :=
  HSBridge.general_hilbert_smith (G := G) (X := X) (n := n)

#print axioms hilbert_smith_conjecture
end Hilbert5
