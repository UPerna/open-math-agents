import Mathlib.NumberTheory.Padics.PadicIntegers
import HSBridge.ChartSmallTorsion

/-! Compact effective images of sufficiently chart-small actions are trivial,
conditional on the named p-adic exclusion and the actual second-countable
compact torsion-free embedding lemma. No countability on the original group
is asserted here: this lemma is for a second-countable quotient only. -/

namespace OMA.GeneralHS
def CertifiedPadicType : Prop :=
  ∀ {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X],
    ¬ FaithfulVAdd ℤ_[p] X

 

def CompactSCTorsionFreeContainsPadic : Prop :=
  ∀ (C : Type) [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
    [T2Space C] [SecondCountableTopology C], Nontrivial C →
    (∀ g : C, IsOfFinOrder g → g = 1) →
    ∃ (p : ℕ) (_ : Fact p.Prime) (ι : Multiplicative ℤ_[p] →* C),
      Continuous ι ∧ Function.Injective ι

theorem compact_chart_small_subsingleton
    (hT : CompactSCTorsionFreeContainsPadic) (hP : CertifiedPadicType)
    {m : ℕ} {X G : Type}
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G]
    [MulAction G X] [ContinuousSMul G X] [FaithfulSMul G X]
    (ψ : OpenPartialHomeomorph X (Fin (m + 1) → ℝ))
    (htarg : Metric.closedBall (0 : Fin (m + 1) → ℝ) 4 ⊆ ψ.target)
    (hsmall : ∀ (g : G) (y : Fin (m + 1) → ℝ), y ∈ Metric.closedBall 0 3 →
      g • ψ.symm y ∈ ψ.source ∧ dist (ψ (g • ψ.symm y)) y < 1 / 10) :
    Subsingleton G := by
  classical
  by_contra hn
  have hnG : Nontrivial G := not_subsingleton_iff_nontrivial.mp hn
  obtain ⟨p, hp, ι, hc, hi⟩ := hT G hnG (chart_small_implies_torsion_free ψ htarg hsmall)
  letI : Fact p.Prime := hp
  let f : ℤ_[p] → G := fun z => ι (Multiplicative.ofAdd z)
  have hfmul : ∀ a b, f (a + b) = f a * f b := fun a b =>
    ι.map_mul (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
  have hfcont : Continuous f := hc.comp continuous_ofAdd
  have hfinj : Function.Injective f := fun _ _ h => congrArg Multiplicative.toAdd (hi h)
  have hf0 : f 0 = 1 := ι.map_one
  let _ : AddAction ℤ_[p] X :=
    { vadd := fun z x => f z • x
      zero_vadd := fun x => by show f 0 • x = x; rw [hf0, one_smul]
      add_vadd := fun a b x => by
        show f (a + b) • x = f a • f b • x
        rw [hfmul, mul_smul] }
  have _ : ContinuousVAdd ℤ_[p] X :=
    ⟨continuous_smul.comp ((hfcont.comp continuous_fst).prodMk continuous_snd)⟩
  have hfaith : FaithfulVAdd ℤ_[p] X :=
    ⟨fun {a b} hab => hfinj (eq_of_smul_eq_smul hab)⟩
  exact hP (n := m + 1) (X := X) p hfaith

#print axioms compact_chart_small_subsingleton
end OMA.GeneralHS
