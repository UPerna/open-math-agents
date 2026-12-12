import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Compactness.SigmaCompact

open Set
open scoped Pointwise
universe u v

theorem compactAction_open_invariant_hull {G : Type v} {X : Type u}
    [Group G] [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [MulAction G X] [ContinuousSMul G X]
    (K : Set X) (hK : IsCompact K) (b : X)
    (pairs : ∀ y : X, ∃ V : Set X, IsOpen V ∧ IsConnected V ∧
      SecondCountableTopology V ∧ b ∈ V ∧ y ∈ V)
    (unionSC : ∀ {ι : Type u} [Countable ι] {V : ι → Set X},
      (∀ i, IsOpen (V i)) → (∀ i, SecondCountableTopology (V i)) →
      SecondCountableTopology (⋃ i, V i : Set X)) :
    ∃ W : Set X, IsOpen W ∧ IsConnected W ∧ IsSigmaCompact W ∧
      SecondCountableTopology W ∧ K ⊆ W ∧ ∀ g : G, g • W = W := by
  classical
  choose B hBo hBc hBsc hbB hyB using
    pairs
  let F : G → X := fun g ↦ g • b
  let C := K ∪ range F
  have hc : IsCompact C := hK.union (isCompact_range (continuous_id.smul continuous_const))
  obtain ⟨I, hI⟩ := hc.elim_finite_subcover B hBo
    (fun z hz ↦ mem_iUnion.mpr ⟨z, hyB z⟩)
  let U : Set X := ⋃ i : (I : Set X), B i
  have hCU : C ⊆ U := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hI hz)
    obtain ⟨hiI, hzi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hiI⟩, hzi⟩
  have hbC : b ∈ C := Or.inr ⟨1, one_smul G b⟩
  have hbU := hCU hbC
  have hUo : IsOpen U := isOpen_iUnion (fun i ↦ hBo i)
  have hUc : IsConnected U := ⟨⟨b, hbU⟩,
    isPreconnected_iUnion ⟨b, mem_iInter.mpr fun i ↦ hbB i⟩ (fun i ↦ (hBc i).2)⟩
  letI : SecondCountableTopology U :=
    unionSC (fun i ↦ hBo i) (fun i ↦ hBsc i)
  letI : LocallyCompactSpace U := hUo.locallyCompactSpace
  let W : Set X := ⋃ g : G, g • U
  have hUsub : U ⊆ W := fun z hz ↦ mem_iUnion.mpr ⟨1, by simpa using hz⟩
  have hWo : IsOpen W := isOpen_iUnion fun g ↦ hUo.smul g
  have hbc : ∀ g : G, b ∈ g • U := by
    intro g
    exact ⟨g⁻¹ • b, hCU (Or.inr ⟨g⁻¹, rfl⟩), by simp⟩
  have hWc : IsConnected W := ⟨⟨b, hUsub hbU⟩,
    isPreconnected_iUnion ⟨b, mem_iInter.mpr hbc⟩
      (fun g ↦ hUc.2.image (g • ·) (continuous_const_smul g).continuousOn)⟩
  let f : G × U → X := fun gu ↦ gu.1 • gu.2.1
  have hf : Continuous f := continuous_fst.smul (continuous_subtype_val.comp continuous_snd)
  have hfW : range f = W := by
    ext z
    constructor
    · rintro ⟨⟨g, u⟩, rfl⟩
      exact mem_iUnion.mpr ⟨g, ⟨u, u.2, rfl⟩⟩
    · intro hz
      obtain ⟨g, x, hx, rfl⟩ := mem_iUnion.mp hz
      exact ⟨(g, ⟨x, hx⟩), rfl⟩
  have hWsig : IsSigmaCompact W := by
    rw [← hfW]
    exact isSigmaCompact_range hf
  let A : W → Set X := fun w ↦ W ∩ B w
  have hAo : ∀ w, IsOpen (A w) := fun w ↦ hWo.inter (hBo w)
  have hAsc : ∀ w, SecondCountableTopology (A w) := by
    intro w
    letI : SecondCountableTopology (B w.1) := hBsc w
    let j : A w → B w.1 := fun v ↦ ⟨v.1, v.2.2⟩
    have hj : Topology.IsInducing j :=
      (Topology.IsInducing.of_comp_iff (g := (Subtype.val : B w.1 → X))
        Topology.IsInducing.subtypeVal).mp Topology.IsInducing.subtypeVal
    exact hj.secondCountableTopology
  obtain ⟨J, hJ, hsub⟩ := hWsig.isLindelof.elim_countable_subcover A hAo
    (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hz, hyB z⟩)
  have hWeq : W = ⋃ i : J, A i := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hsub hz)
      obtain ⟨hiJ, hiA⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨⟨i, hiJ⟩, hiA⟩
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact hi.1
  have hWsc : SecondCountableTopology W := by
    letI : Countable J := hJ.to_subtype
    rw [hWeq]
    exact unionSC (fun i ↦ hAo i) (fun i ↦ hAsc i)
  exact ⟨W, hWo, hWc, hWsig, hWsc, fun z hz ↦ hUsub (hCU (Or.inl hz)),
    fun g ↦ by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨j, x, hx, rfl⟩ := mem_iUnion.mp hy
        exact mem_iUnion.mpr ⟨g*j, x, hx, mul_smul g j x⟩
      · intro hz
        obtain ⟨j, x, hx, rfl⟩ := mem_iUnion.mp hz
        exact ⟨(g⁻¹*j) • x, mem_iUnion.mpr ⟨g⁻¹*j, x, hx, rfl⟩, by simp [mul_smul]⟩⟩
#print axioms compactAction_open_invariant_hull
