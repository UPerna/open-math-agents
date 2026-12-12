import HSBridge.ChartControl
import HSBridge.InvariantHull
import HSBridge.EffectiveQuotient
import HSBridge.ManifoldNeighborhoods
import HSBridge.CompactElimination
import Mathlib.Geometry.Manifold.HasGroupoid

/-! Compact actions on a possibly non-second-countable manifold.
The compact image, not the original group, is second countable. -/

namespace HSBridge
open Set Topology TopologicalSpace
open scoped Pointwise
set_option maxHeartbeats 1300000

/-- Restricting to an invariant second-countable neighborhood preserves the
chart bound. Passing to the effective quotient makes the action faithful. -/
theorem compact_chart_small_fixes
    (hT : OMA.GeneralHS.CompactSCTorsionFreeContainsPadic)
    (hP : OMA.GeneralHS.CertifiedPadicType)
    {m : ℕ} {H X : Type}
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X]
    [MulAction H X] [ContinuousSMul H X]
    (ψ : OpenPartialHomeomorph X (Fin (m + 1) → ℝ))
    (h4 : Metric.closedBall (0 : Fin (m + 1) → ℝ) 4 ⊆ ψ.target)
    (hsmall : ∀ (h : H) (y : Fin (m + 1) → ℝ), y ∈ Metric.closedBall 0 3 →
      h • ψ.symm y ∈ ψ.source ∧ dist (ψ (h • ψ.symm y)) y < 1 / 10)
    (h : H) (x : X) : h • x = x := by
  classical
  let C := ψ.symm '' Metric.closedBall (0 : Fin (m + 1) → ℝ) 4
  have hC : IsCompact C :=
    (isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono h4)
  have hc : ∀ y : X, ∃ V : Set X, IsOpen V ∧ IsConnected V ∧
      SecondCountableTopology V ∧ x ∈ V ∧ y ∈ V :=
    exists_open_connected_secondCountable_pair (m + 1) x
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (m + 1))) X
  obtain ⟨W, hWo, hWc, _, hWsc, hCW, hWinv⟩ :=
    compactAction_open_invariant_hull (G := H) (C ∪ {x}) (hC.union isCompact_singleton) x hc
      (fun a b => secondCountable_iUnion_open a b)
  letI : SecondCountableTopology W := hWsc
  letI : ConnectedSpace W := isConnected_iff_connectedSpace.mp hWc
  let U : Opens X := ⟨W, hWo⟩
  letI : ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) W :=
    inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) U)
  let xW : W := ⟨x, hCW (Or.inr rfl)⟩
  have stable (a : H) (z : X) (hz : z ∈ W) : a • z ∈ W :=
    hWinv a ▸ (show a • z ∈ a • W from ⟨z, hz, rfl⟩)
  letI : MulAction H W :=
    { smul := fun a z => ⟨a • z.1, stable a z.1 z.2⟩
      one_smul := fun z => Subtype.ext (one_smul H z.1)
      mul_smul := fun a b z => Subtype.ext (mul_smul a b z.1) }
  letI : ContinuousSMul H W :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk
      (fun z : H × W => stable z.1 z.2.1 z.2.2)⟩
  let Q := HSCompact.EffectiveQuotient (H := H) (W := W)
  letI : CompactSpace Q := inferInstance
  have hUne : Nonempty U := ⟨xW⟩
  let φ := ψ.subtypeRestr hUne
  have hφ4 : Metric.closedBall (0 : Fin (m + 1) → ℝ) 4 ⊆ φ.target := by
    intro y hy
    have ht := h4 hy
    have hyW : ψ.symm y ∈ W := hCW (Or.inl ⟨y, hy, rfl⟩)
    have hmem := ψ.map_subtype_source hUne (x := (⟨ψ.symm y, hyW⟩ : U)) (ψ.map_target ht)
    simpa [ψ.right_inv ht, φ] using hmem
  have hφsmall : ∀ (q : Q) (y : Fin (m + 1) → ℝ), y ∈ Metric.closedBall 0 3 →
      q • φ.symm y ∈ φ.source ∧ dist (φ (q • φ.symm y)) y < 1 / 10 := by
    intro q y hy
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    have hy4 := hφ4 (Metric.closedBall_subset_closedBall (by norm_num : (3 : ℝ) ≤ 4) hy)
    have hval : (φ.symm y : X) = ψ.symm y := ψ.subtypeRestr_symm_apply hUne hy4
    rw [HSCompact.mk_smul, OpenPartialHomeomorph.subtypeRestr_source]
    change a • (φ.symm y : X) ∈ ψ.source ∧ dist (ψ (a • (φ.symm y : X))) y < 1 / 10
    rw [hval]
    exact hsmall a y hy
  let hQ : Subsingleton Q := OMA.GeneralHS.compact_chart_small_subsingleton (m := m) (X := W) (G := Q) hT (@hP) φ hφ4 hφsmall
  have heq : (QuotientGroup.mk h : Q) = 1 := hQ.elim _ _
  have hx := congrArg (fun q : Q => q • xW) heq
  rw [HSCompact.mk_smul, one_smul] at hx
  exact congrArg Subtype.val hx

#print axioms compact_chart_small_fixes
end HSBridge
