import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

namespace HSBridge
set_option maxHeartbeats 800000
open Set Topology

/-- All elements of the ambient action sufficiently close to the identity
obey one chart bound uniformly on the compact radius-three ball. -/
theorem exists_chart_control {m : ℕ} {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (ψ : OpenPartialHomeomorph X (Fin (m + 1) → ℝ))
    (h4 : Metric.closedBall (0 : Fin (m + 1) → ℝ) 4 ⊆ ψ.target) :
    ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧
      ∀ g ∈ U, ∀ y ∈ Metric.closedBall (0 : Fin (m + 1) → ℝ) 3,
        g • ψ.symm y ∈ ψ.source ∧ dist (ψ (g • ψ.symm y)) y < 1 / 10 := by
  let E := Fin (m + 1) → ℝ
  let f : G × E → X := fun z => z.1 • ψ.symm z.2
  let A : Set (G × E) := Prod.snd ⁻¹' ψ.target
  have hA : IsOpen A := ψ.open_target.preimage continuous_snd
  have hf : ContinuousOn f A :=
    continuous_fst.continuousOn.smul (ψ.continuousOn_symm.comp continuous_snd.continuousOn (fun _ hz => hz))
  let B : Set (G × E) := A ∩ f ⁻¹' ψ.source
  have hB : IsOpen B := hf.isOpen_inter_preimage hA ψ.open_source
  have hψf : ContinuousOn (fun z => ψ (f z)) B :=
    ψ.continuousOn.comp (hf.mono inter_subset_left) (fun _ hz => hz.2)
  let N : Set (G × E) := B ∩ {z | dist (ψ (f z)) z.2 < 1 / 10}
  have hN : IsOpen N := by
    exact (continuous_dist.comp_continuousOn (hψf.prodMk continuous_snd.continuousOn)).isOpen_inter_preimage hB isOpen_Iio
  have h3 : Metric.closedBall (0 : E) 3 ⊆ ψ.target :=
    (Metric.closedBall_subset_closedBall (by norm_num : (3 : ℝ) ≤ 4)).trans h4
  have hprod : ({1} : Set G) ×ˢ Metric.closedBall (0 : E) 3 ⊆ N := by
    rintro ⟨g, y⟩ ⟨hg, hy⟩
    have hg' : g = 1 := hg
    subst g
    have hy' := h3 hy
    refine ⟨⟨hy', ?_⟩, ?_⟩
    · simpa [f] using ψ.map_target hy'
    · simpa [f, ψ.right_inv hy'] using (show (0 : ℝ) < 1 / 10 by norm_num)
  obtain ⟨U, V, hu, _, hu1, hv, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : E) 3) hN hprod
  refine ⟨U, hu, hu1 rfl, fun g hg y hy => ?_⟩
  have hz : (g, y) ∈ N := hUV (show (g, y) ∈ U ×ˢ V from ⟨hg, hv hy⟩)
  exact ⟨hz.1.2, hz.2⟩

#print axioms exists_chart_control
end HSBridge
