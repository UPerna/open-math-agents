import HSBridge.CompactAction

namespace HSBridge
open Set Topology

/-- Faithfulness on a Hausdorff space forces the acting topology to be Hausdorff. -/
theorem t2_of_faithful_action {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    [FaithfulSMul G X] : T2Space G :=
  T2Space.of_injective_continuous
    (f := fun g (x : X) => g • x)
    (fun _ _ h => eq_of_smul_eq_smul (congrFun h))
    (continuous_pi fun _ => continuous_id.smul continuous_const)

/-- P-adic exclusion on second-countable manifolds rules out every sufficiently
small subgroup of a faithful locally compact action on a positive-dimensional
manifold. Neither the ambient group nor the manifold must be second countable. -/
theorem exists_noSmallSubgroups_neighborhood
    (hT : OMA.GeneralHS.CompactSCTorsionFreeContainsPadic)
    (hP : OMA.GeneralHS.CertifiedPadicType)
    {m : ℕ} {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X]
    [MulAction G X] [ContinuousSMul G X] [FaithfulSMul G X] :
    ∃ V : Set G, IsOpen V ∧ 1 ∈ V ∧
      ∀ H : Subgroup G, (H : Set G) ⊆ V → H = ⊥ := by
  classical
  letI : T2Space G := t2_of_faithful_action (X := X)
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨ψ, _, _, h4⟩ := NewmanProof.exists_chart_ball4 (m := m) x₀
  obtain ⟨U, hUo, hU1, hsmall⟩ := exists_chart_control (G := G) ψ h4
  obtain ⟨K, hK, hK1, hKU⟩ := exists_compact_subset hUo hU1
  refine ⟨interior K, isOpen_interior, hK1, fun H hH => ?_⟩
  let C := H.topologicalClosure
  have hCK : (C : Set G) ⊆ K :=
    closure_minimal (hH.trans interior_subset) hK.isClosed
  letI : CompactSpace C :=
    isCompact_iff_compactSpace.mp
      (hK.of_isClosed_subset (Subgroup.isClosed_topologicalClosure H) hCK)
  have hc : ∀ a : C, ∀ x : X, a • x = x :=
    compact_chart_small_fixes (m := m) (H := C) (X := X) hT (@hP) ψ h4
      (fun a y hy => hsmall (a : G) (hKU (hCK a.2)) y hy)
  apply le_antisymm _ bot_le
  intro g hg
  rw [Subgroup.mem_bot]
  apply eq_of_smul_eq_smul (α := X)
  intro x
  rw [one_smul]
  exact hc ⟨g, Subgroup.le_topologicalClosure H hg⟩ x

#print axioms t2_of_faithful_action
#print axioms exists_noSmallSubgroups_neighborhood
end HSBridge
