import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Bases
import Mathlib.Algebra.Group.Action.End
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Separation.Hausdorff

set_option Elab.async false
set_option maxHeartbeats 50000

namespace HSCompact
open Set Function Topology

variable {H W : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [TopologicalSpace W] [MulAction H W] [ContinuousSMul H W]

abbrev actionKernel := (MulAction.toPermHom H W).ker
abbrev EffectiveQuotient := H ⧸ actionKernel (H := H) (W := W)

private def permRep : EffectiveQuotient (H := H) (W := W) →* Equiv.Perm W :=
  QuotientGroup.lift _ (MulAction.toPermHom H W) le_rfl

instance quotientAction : MulAction (EffectiveQuotient (H := H) (W := W)) W :=
  MulAction.compHom W (permRep (H := H) (W := W))

@[simp] theorem mk_smul (h : H) (w : W) :
    (QuotientGroup.mk h : EffectiveQuotient (H := H) (W := W)) • w = h • w := rfl

instance quotientContinuousSMul : ContinuousSMul (EffectiveQuotient (H := H) (W := W)) W where
  continuous_smul := by
    rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap (IsOpenQuotientMap.id (X := W))).continuous_comp_iff]
    exact continuous_smul (M := H) (X := W)

instance quotientFaithfulSMul : FaithfulSMul (EffectiveQuotient (H := H) (W := W)) W where
  eq_of_smul_eq_smul h := by
    apply (QuotientGroup.injective_lift_iff (actionKernel (H := H) (W := W))
      (MulAction.toPermHom H W) le_rfl).2 rfl
    ext x
    exact h x

theorem isClosed_actionKernel [T2Space W] :
    IsClosed (actionKernel (H := H) (W := W) : Set H) := by
  have heq : (actionKernel (H := H) (W := W) : Set H) = ⋂ w : W, {h : H | h • w = w} := by
    ext h
    change MulAction.toPermHom H W h = 1 ↔ _
    rw [Set.mem_iInter]
    exact ⟨fun he w => congrArg (fun p : Equiv.Perm W => p w) he, fun he => Equiv.ext he⟩
  rw [heq]
  exact isClosed_iInter fun w => isClosed_eq (continuous_smul.comp (continuous_id.prodMk continuous_const)) continuous_const

instance quotientT2 [T2Space W] : T2Space (EffectiveQuotient (H := H) (W := W)) := by
  letI : IsClosed (actionKernel (H := H) (W := W) : Set H) := isClosed_actionKernel
  infer_instance

theorem secondCountable_of_compact_faithful {K Y : Type*} [Group K] [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MulAction K Y] [ContinuousSMul K Y] [FaithfulSMul K Y] : SecondCountableTopology K := by
  obtain ⟨d, hc, hd⟩ := TopologicalSpace.exists_countable_dense Y
  letI : Countable d := hc.to_subtype
  let ev : K → (d → Y) := fun k y => k • (y : Y)
  have hevc : Continuous ev := continuous_pi fun _ => continuous_smul.comp (continuous_id.prodMk continuous_const)
  have hevI : Injective ev := by
    intro a b hab
    apply eq_of_smul_eq_smul (α := Y)
    have hclosed : IsClosed {y : Y | a • y = b • y} :=
      isClosed_eq (continuous_const_smul _) (continuous_const_smul _)
    have hsub : d ⊆ {y : Y | a • y = b • y} := fun y hy => congrFun hab ⟨y, hy⟩
    intro y
    apply hclosed.closure_subset_iff.mpr hsub
    rw [hd.closure_eq]
    exact mem_univ _
  exact (hevc.isClosedEmbedding hevI).isEmbedding.secondCountableTopology

instance quotientSecondCountable [CompactSpace H] [T2Space W] [SecondCountableTopology W] :
    SecondCountableTopology (EffectiveQuotient (H := H) (W := W)) :=
  secondCountable_of_compact_faithful (Y := W)

#print axioms quotientContinuousSMul
#print axioms quotientFaithfulSMul
#print axioms quotientT2
#print axioms quotientSecondCountable
end HSCompact
