import HSBridge.EffectiveQuotient

/-! The quotient must discard invisible elements but preserve visible ones. -/
namespace HSBridge.Tests

example {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MulAction H PUnit] [ContinuousSMul H PUnit] :
    Subsingleton (HSCompact.EffectiveQuotient (H := H) (W := PUnit)) :=
  ⟨fun _ _ => eq_of_smul_eq_smul (α := PUnit) fun _ => Subsingleton.elim _ _⟩

example {H X : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [TopologicalSpace X] [MulAction H X] [ContinuousSMul H X] [FaithfulSMul H X] :
    Function.Injective (fun h : H =>
      (QuotientGroup.mk h : HSCompact.EffectiveQuotient (H := H) (W := X))) := by
  intro a b hab
  apply eq_of_smul_eq_smul (α := X)
  intro x
  simpa only [HSCompact.mk_smul] using congrArg (fun q =>
    (q : HSCompact.EffectiveQuotient (H := H) (W := X)) • x) hab

end HSBridge.Tests
