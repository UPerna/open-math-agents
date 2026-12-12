import FCSolution

/-! Exact statement adapter from the pinned certified p-adic exclusion to
Left to Solve general Hilbert–Smith R1.H3, checked on the upstream toolchain. -/

namespace DeskHilbertSmith
open scoped Manifold

def H3 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
      (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y],
      ¬ FaithfulVAdd ℤ_[p] Y

theorem h3 : H3 := by
  intro n _ Y _ _ _ _ _ p _ _ _
  exact Hilbert5.hilbert_smith_padic_formulation.variants.second_countable (n := n) p

#print axioms h3
#print axioms HSFormal.Lemma7.compactTorsionFreeContainsPadic
end DeskHilbertSmith
