import HSBridge.NoSmallSubgroups
import FormalConjecturesForMathlib.Geometry.Manifold.LieGroupPresentation
import Mathlib.Algebra.Group.Shrink
import Mathlib.Logic.Small.Basic
import Mathlib.Logic.Small.Set
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.Sequences

/-! Universe descent and zero dimension adapted from Cameron-Lyons, LTS PR #174315. -/
namespace HSBridge
open scoped Topology
open scoped Manifold ContDiff
theorem hilbert_smith_dim_zero {G : Type*} [Group G] [TopologicalSpace G]
    {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) X]
    [MulAction G X] [FaithfulSMul G X] :
    AdmitsLieGroupStructure G := by
  have hsub_eucl : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    (EuclideanSpace.equiv (Fin 0) ℝ).injective.subsingleton
  have hopen_sing : ∀ x : X, IsOpen ({x} : Set X) := by
    intro x
    let e := chartAt (EuclideanSpace ℝ (Fin 0)) x
    have hx : x ∈ e.source := mem_chart_source (EuclideanSpace ℝ (Fin 0)) x
    have heq : e.source = ({x} : Set X) := by
      ext y
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hy ↦ e.injOn hy hx (hsub_eucl.elim (e y) (e x)), ?_⟩
      rintro rfl
      exact hx
    simpa [heq] using e.open_source
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hclopen : IsClopen ({x₀} : Set X) := ⟨isClosed_singleton, hopen_sing x₀⟩
  have huniv : ({x₀} : Set X) = Set.univ := hclopen.eq_univ ⟨x₀, Set.mem_singleton x₀⟩
  have hall_eq : ∀ y : X, y = x₀ := fun y ↦
    Set.mem_singleton_iff.mp (huniv.symm ▸ Set.mem_univ y)
  have : Subsingleton G :=
    ⟨fun g₁ g₂ ↦ eq_of_smul_eq_smul (fun x ↦ (hall_eq _).trans (hall_eq _).symm)⟩
  have : DiscreteTopology G := Subsingleton.discreteTopology
  exact admitsLieGroupStructure_of_discreteTopology

theorem firstCountable_of_chartedSpace (n : ℕ) {X : Type*}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] :
    FirstCountableTopology X := by
  refine ⟨fun x ↦ ?_⟩
  let c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hnhds : nhds x = Filter.comap c (nhds (c x)) ⊓ Filter.principal c.source := by
    apply le_antisymm
    · exact le_inf
        (c.continuousAt (mem_chart_source _ x)).tendsto.le_comap
        (Filter.le_principal_iff.mpr (chart_source_mem_nhds _ x))
    · intro s hs
      have hsymm : ContinuousAt c.symm (c x) := c.continuousAt_symm (mem_chart_target _ x)
      have hpre : c.symm ⁻¹' s ∈ nhds (c x) := by
        have hcx : c.symm (c x) = x := c.left_inv (mem_chart_source _ x)
        exact hsymm.preimage_mem_nhds (by rwa [hcx])
      refine Filter.mem_of_superset
        (Filter.inter_mem_inf (Filter.preimage_mem_comap hpre)
          (Filter.mem_principal_self c.source)) ?_
      intro y ⟨hy1, hy2⟩
      have hinv : c.symm (c y) = y := c.left_inv hy2
      simpa [hinv] using hy1
  rw [hnhds]
  infer_instance

theorem small_closure_of_firstCountable_t2 {X : Type*}
    [TopologicalSpace X] [T2Space X] [FirstCountableTopology X]
    {S : Set X} [Small.{0} S] : Small.{0} (closure S) := by
  have hex : ∀ y : closure S, ∃ u : ℕ → S, Filter.Tendsto (fun k ↦ (u k : X)) Filter.atTop (nhds y.1) := by
    intro y
    obtain ⟨v, hvS, hvT⟩ := mem_closure_iff_seq_limit.mp y.2
    exact ⟨fun k ↦ ⟨v k, hvS k⟩, hvT⟩
  choose f hf using hex
  have hf_inj : Function.Injective f := by
    intro y₁ y₂ hEq
    apply Subtype.ext
    exact tendsto_nhds_unique (hf y₁) (by rw [hEq]; exact hf y₂)
  exact small_of_injective hf_inj

theorem small_of_connected_t2_manifold (n : ℕ) {X : Type*}
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] : Small.{0} X := by
  have : FirstCountableTopology X := firstCountable_of_chartedSpace n
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  let step (α : Ordinal.{0}) (f : ∀ β < α, Set X) : Set X :=
    {x₀} ∪ closure (⋃ β : Set.Iio α, ⋃ x ∈ f β.1 β.2,
      (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
  let A : Ordinal.{0} → Set X := WellFoundedLT.fix step
  have hA_eq (α : Ordinal.{0}) :
      A α = {x₀} ∪ closure (⋃ β : Set.Iio α, ⋃ x ∈ A β.1,
        (chartAt (EuclideanSpace ℝ (Fin n)) x).source) :=
    WellFoundedLT.fix_eq step α
  have hsrc_small (x : X) : Small.{0} (chartAt (EuclideanSpace ℝ (Fin n)) x).source := by
    let c := chartAt (EuclideanSpace ℝ (Fin n)) x
    refine small_of_injective (f := fun y : c.source ↦ c y.1) ?_
    intro y₁ y₂ hEq
    dsimp only at hEq
    apply Subtype.ext
    have h1 := c.left_inv y₁.2
    have h2 := c.left_inv y₂.2
    rw [← h1, ← h2, hEq]
  have hA_small : ∀ α : Ordinal.{0}, Small.{0} (A α) := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      rw [hA_eq α]
      have hinner : ∀ β : Set.Iio α,
          Small.{0} (⋃ x ∈ A β.1, (chartAt (EuclideanSpace ℝ (Fin n)) x).source) := by
        intro β
        have hβ : Small.{0} (A β.1) := ih β.1 β.2
        exact @small_biUnion.{0} _ _ (A β.1) hβ
          (fun x _ ↦ (chartAt (EuclideanSpace ℝ (Fin n)) x).source) (fun x _ ↦ hsrc_small x)
      have hunion : Small.{0} (⋃ β : Set.Iio α, ⋃ x ∈ A β.1,
          (chartAt (EuclideanSpace ℝ (Fin n)) x).source) :=
        @small_iUnion.{0} _ _ (Ordinal.small_Iio α) _ hinner
      have hcl : Small.{0} (closure (⋃ β : Set.Iio α, ⋃ x ∈ A β.1,
          (chartAt (EuclideanSpace ℝ (Fin n)) x).source)) :=
        @small_closure_of_firstCountable_t2 _ _ _ _ _ hunion
      have hsing : Small.{0} ({x₀} : Set X) := inferInstance
      exact @small_union.{0} _ _ _ hsing hcl
  let om1 : Ordinal.{0} := Ordinal.omega 1
  have hom1_lim : Order.IsSuccLimit om1 := Cardinal.isSuccLimit_omega 1
  let U : Set X := ⋃ α : Set.Iio om1, A α.1
  have h0_lt : (0 : Ordinal.{0}) < om1 := hom1_lim.bot_lt
  have hU_ne : U.Nonempty := by
    refine ⟨x₀, Set.mem_iUnion.mpr ⟨⟨0, h0_lt⟩, ?_⟩⟩
    rw [hA_eq 0]
    exact Or.inl rfl
  have hU_open : IsOpen U := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨⟨α, hα⟩, hxα⟩ := Set.mem_iUnion.mp hx
    have hsucc : Order.succ α < om1 := hom1_lim.succ_lt hα
    refine ⟨(chartAt (EuclideanSpace ℝ (Fin n)) x).source, ?_,
      (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source, mem_chart_source _ x⟩
    intro y hy
    refine Set.mem_iUnion.mpr ⟨⟨Order.succ α, hsucc⟩, ?_⟩
    rw [hA_eq (Order.succ α)]
    refine Or.inr (subset_closure ?_)
    exact Set.mem_iUnion.mpr ⟨⟨α, Order.lt_succ α⟩, Set.mem_biUnion hxα hy⟩
  have hU_closed : IsClosed U := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    obtain ⟨u, huU, huT⟩ := mem_closure_iff_seq_limit.mp hy
    have hchoose : ∀ k : ℕ, ∃ α : Ordinal.{0}, α < om1 ∧ u k ∈ A α := by
      intro k
      obtain ⟨⟨α, hα⟩, hmem⟩ := Set.mem_iUnion.mp (huU k)
      exact ⟨α, hα, hmem⟩
    choose α hα_lt huα using hchoose
    let β : Ordinal.{0} := ⨆ k : ℕ, α k
    have hβ_lt : β < om1 := Ordinal.iSup_lt_omega_one hα_lt
    have hβ_bdd : BddAbove (Set.range α) := ⟨om1, by rintro _ ⟨k, rfl⟩; exact (hα_lt k).le⟩
    have hsucc : Order.succ β < om1 := hom1_lim.succ_lt hβ_lt
    refine Set.mem_iUnion.mpr ⟨⟨Order.succ β, hsucc⟩, ?_⟩
    rw [hA_eq (Order.succ β)]
    refine Or.inr ?_
    refine mem_closure_iff_seq_limit.mpr ⟨u, fun k ↦ ?_, huT⟩
    have hk_lt : α k < Order.succ β := Order.lt_succ_of_le (le_ciSup hβ_bdd k)
    exact Set.mem_iUnion.mpr
      ⟨⟨α k, hk_lt⟩, Set.mem_biUnion (huα k) (mem_chart_source _ (u k))⟩
  have hU_univ : U = Set.univ := IsClopen.eq_univ ⟨hU_closed, hU_open⟩ hU_ne
  have hU_small : Small.{0} U :=
    @small_iUnion.{0} _ _ (Ordinal.small_Iio om1) _ (fun α ↦ hA_small α.1)
  rw [hU_univ] at hU_small
  exact small_of_surjective (f := fun x : (Set.univ : Set X) ↦ x.1)
    (fun x ↦ ⟨⟨x, Set.mem_univ x⟩, rfl⟩)

theorem admitsLieGroupStructure_of_continuousMulEquiv
    {G : Type*} [Group G] [TopologicalSpace G]
    {G' : Type*} [Group G'] [TopologicalSpace G']
    (φ : G' ≃ₜ* G) (hG' : AdmitsLieGroupStructure G') :
    AdmitsLieGroupStructure G := by
  obtain ⟨m, ⟨p⟩⟩ := hG'
  let L := p.carrier
  let _ : TopologicalSpace L := p.topologicalSpace
  let _ : Group L := p.group
  have _ : T2Space L := p.t2Space
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin m)) L := p.chartedSpace
  have _ : IsManifold (𝓡 m) ω L := p.isManifold
  have _ : LieGroup (𝓡 m) ω L := p.lieGroup
  let ψ : G ≃ₜ* L := φ.symm.trans p.equiv
  let e : G ≃ₜ L := ψ.toHomeomorph
  have _ : T2Space G := e.isEmbedding.t2Space
  let csG : ChartedSpace (EuclideanSpace ℝ (Fin m)) G :=
    { atlas := { c' | ∃ c ∈ atlas (EuclideanSpace ℝ (Fin m)) L,
          c' = e.toOpenPartialHomeomorph.trans c }
      chartAt := fun g ↦
        e.toOpenPartialHomeomorph.trans (chartAt (EuclideanSpace ℝ (Fin m)) (e g))
      mem_chart_source := fun g ↦ by simp
      chart_mem_atlas := fun g ↦
        ⟨chartAt (EuclideanSpace ℝ (Fin m)) (e g),
          chart_mem_atlas (EuclideanSpace ℝ (Fin m)) (e g), rfl⟩ }
  have hManG : IsManifold (𝓡 m) ω G := by
    refine isManifold_of_contDiffOn (𝓡 m) ω G ?_
    intro c₁' c₂' hc₁' hc₂'
    rcases hc₁' with ⟨c₁, hc₁, rfl⟩
    rcases hc₂' with ⟨c₂, hc₂, rfl⟩
    have hmem := (contDiffGroupoid ω (𝓡 m)).compatible hc₁ hc₂
    have hcd : ContDiffOn ℝ ω
        ((c₁.symm.trans c₂) : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
        (c₁.symm.trans c₂).source := by
      simpa [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hmem.1
    have hsrc : ((e.toOpenPartialHomeomorph.trans c₁).symm.trans
        (e.toOpenPartialHomeomorph.trans c₂)).source = (c₁.symm.trans c₂).source := by
      ext y; simp
    have hfun : ∀ y ∈ (c₁.symm.trans c₂).source,
        ((e.toOpenPartialHomeomorph.trans c₁).symm.trans
          (e.toOpenPartialHomeomorph.trans c₂)) y = (c₁.symm.trans c₂) y := by
      intro y _; simp
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ]
    rw [hsrc]
    exact hcd.congr hfun
  have hψ : ContMDiff (𝓡 m) (𝓡 m) ω e := by
    intro g
    rw [contMDiffAt_iff]
    refine ⟨e.continuous.continuousAt, ?_⟩
    have hpt : extChartAt (𝓡 m) g g = chartAt (EuclideanSpace ℝ (Fin m)) (e g) (e g) := rfl
    have htarget : (chartAt (EuclideanSpace ℝ (Fin m)) (e g)).target ∈
        nhds (extChartAt (𝓡 m) g g) := by
      rw [hpt]
      exact (chartAt (EuclideanSpace ℝ (Fin m)) (e g)).open_target.mem_nhds (mem_chart_target _ _)
    refine (contDiffWithinAt_id (𝕜 := ℝ) (n := ω) (s := Set.range (𝓡 m))).congr_of_eventuallyEq
      ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds htarget] with y hy
      change (chartAt (EuclideanSpace ℝ (Fin m)) (e g))
        (e (e.symm ((chartAt (EuclideanSpace ℝ (Fin m)) (e g)).symm y))) = y
      simp [(chartAt (EuclideanSpace ℝ (Fin m)) (e g)).right_inv hy]
    · change (chartAt (EuclideanSpace ℝ (Fin m)) (e g))
        (e (e.symm ((chartAt (EuclideanSpace ℝ (Fin m)) (e g)).symm
          ((chartAt (EuclideanSpace ℝ (Fin m)) (e g)) (e g))))) =
        (chartAt (EuclideanSpace ℝ (Fin m)) (e g)) (e g)
      simp [(chartAt (EuclideanSpace ℝ (Fin m)) (e g)).left_inv (mem_chart_source _ _)]
  have hψs : ContMDiff (𝓡 m) (𝓡 m) ω e.symm := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨e.symm.continuous.continuousAt, ?_⟩
    have hpt : extChartAt (𝓡 m) x x = chartAt (EuclideanSpace ℝ (Fin m)) x x := rfl
    have htarget : (chartAt (EuclideanSpace ℝ (Fin m)) x).target ∈
        nhds (extChartAt (𝓡 m) x x) := by
      rw [hpt]
      exact (chartAt (EuclideanSpace ℝ (Fin m)) x).open_target.mem_nhds (mem_chart_target _ _)
    refine (contDiffWithinAt_id (𝕜 := ℝ) (n := ω) (s := Set.range (𝓡 m))).congr_of_eventuallyEq
      ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds htarget] with y hy
      change (chartAt (EuclideanSpace ℝ (Fin m)) (e (e.symm x)))
        (e (e.symm ((chartAt (EuclideanSpace ℝ (Fin m)) x).symm y))) = y
      simp [(chartAt (EuclideanSpace ℝ (Fin m)) x).right_inv hy]
    · change (chartAt (EuclideanSpace ℝ (Fin m)) (e (e.symm x)))
        (e (e.symm ((chartAt (EuclideanSpace ℝ (Fin m)) x).symm
          ((chartAt (EuclideanSpace ℝ (Fin m)) x) x)))) =
        (chartAt (EuclideanSpace ℝ (Fin m)) x) x
      simp [(chartAt (EuclideanSpace ℝ (Fin m)) x).left_inv (mem_chart_source _ _)]
  have hmul : ContMDiff ((𝓡 m).prod (𝓡 m)) (𝓡 m) ω (fun q : G × G ↦ q.1 * q.2) := by
    have heq : (fun q : G × G ↦ q.1 * q.2) =
        (e.symm ∘ (fun q : L × L ↦ q.1 * q.2) ∘ Prod.map e e) := by
      funext ⟨a, b⟩; simp [e, Prod.map]
    rw [heq]
    exact hψs.comp ((contMDiff_mul (I := 𝓡 m) (n := ω)).comp (hψ.prodMap hψ))
  have hinv : ContMDiff (𝓡 m) (𝓡 m) ω (fun a : G ↦ a⁻¹) := by
    have heq : (fun a : G ↦ a⁻¹) = (e.symm ∘ (fun z : L ↦ z⁻¹) ∘ e) := by
      funext a; simp [e]
    rw [heq]
    exact hψs.comp ((contMDiff_inv (𝓡 m) ω).comp hψ)
  have hLieG : LieGroup (𝓡 m) ω G :=
    { contMDiff_mul := hmul
      contMDiff_inv := hinv }
  exact ⟨m, ⟨{
    carrier := G
    topologicalSpace := inferInstance
    group := inferInstance
    t2Space := inferInstance
    chartedSpace := csG
    isManifold := hManG
    lieGroup := hLieG
    equiv := ContinuousMulEquiv.refl G
  }⟩⟩

/-- Unrestricted action conclusion from the analytic NSS theorem and the two second-countable inputs. -/
theorem hilbertSmith_of_small_inputs
    (nssLie : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [LocallyCompactSpace G] [T2Space G],
      (∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
        ∀ H : Subgroup G, (H : Set G) ⊆ V → H = ⊥) → AdmitsLieGroupStructure G)
    (hT : OMA.GeneralHS.CompactSCTorsionFreeContainsPadic)
    (hP : OMA.GeneralHS.CertifiedPadicType)
    {G : Type*} [Group G] [TopologicalSpace G] {n : ℕ} {X : Type*}
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MulAction G X] [ContinuousSMul G X] [FaithfulSMul G X] :
    AdmitsLieGroupStructure G := by
  by_cases hn0 : n = 0
  · subst hn0
    exact hilbert_smith_dim_zero (X := X)
  · have hSmallX : Small.{0} X := small_of_connected_t2_manifold n
    let actX (g : G) (x : X) : X := g • x
    have hactX_inj : Function.Injective actX := fun _ _ h ↦ eq_of_smul_eq_smul (congrFun h)
    have : Small.{0} G := small_of_injective hactX_inj
    let X' : Type := Shrink.{0} X
    let eX : X' ≃ X := (equivShrink.{0} X).symm
    let _ : TopologicalSpace X' := TopologicalSpace.induced eX inferInstance
    let eX_hom : X' ≃ₜ X :=
      { toEquiv := eX
        continuous_toFun := continuous_induced_dom
        continuous_invFun := by
          rw [continuous_induced_rng]
          change Continuous (eX ∘ eX.symm)
          simpa [Function.comp_def] using continuous_id' }
    have _ : T2Space X' := eX_hom.isEmbedding.t2Space
    have _ : ConnectedSpace X' := eX_hom.symm.surjective.connectedSpace eX_hom.symm.continuous
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) X' := eX_hom.symm.chartedSpace
    let G' : Type := Shrink.{0} G
    let φ_mul : G' ≃* G := Shrink.mulEquiv
    let _ : TopologicalSpace G' := TopologicalSpace.induced φ_mul inferInstance
    let φ : G' ≃ₜ* G :=
      { toMulEquiv := φ_mul
        continuous_toFun := continuous_induced_dom
        continuous_invFun := by
          rw [continuous_induced_rng]
          change Continuous (φ_mul ∘ φ_mul.symm)
          simpa [Function.comp_def] using continuous_id' }
    have _ : IsTopologicalGroup G' :=
      { continuous_mul := by
          have heq : (fun p : G' × G' ↦ p.1 * p.2) =
              (φ.symm ∘ (fun q : G × G ↦ q.1 * q.2) ∘ Prod.map φ φ) := by
            funext ⟨a, b⟩; simp [Prod.map]
          rw [heq]
          exact φ.symm.continuous.comp (continuous_mul.comp (φ.continuous.prodMap φ.continuous))
        continuous_inv := by
          have heq : (fun a : G' ↦ a⁻¹) = (φ.symm ∘ (fun g : G ↦ g⁻¹) ∘ φ) := by
            funext a; simp
          rw [heq]
          exact φ.symm.continuous.comp (continuous_inv.comp φ.continuous) }
    have _ : LocallyCompactSpace G' := φ.toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
    let _ : MulAction G' X' :=
      { smul := fun g' x' ↦ eX.symm ((φ g') • (eX x'))
        one_smul := fun x' ↦ by show eX.symm ((φ 1) • eX x') = x'; simp
        mul_smul := fun g₁' g₂' x' ↦ by
          show eX.symm ((φ (g₁' * g₂')) • eX x') =
            eX.symm ((φ g₁') • eX (eX.symm ((φ g₂') • eX x')))
          simp [map_mul, mul_smul] }
    have _ : ContinuousSMul G' X' :=
      ⟨eX_hom.symm.continuous.comp
        (continuous_smul.comp ((φ.continuous.comp continuous_fst).prodMk
          (eX_hom.continuous.comp continuous_snd)))⟩
    have hFaith' : FaithfulSMul G' X' :=
      ⟨fun {g₁ g₂} h ↦ φ.injective (eq_of_smul_eq_smul fun x ↦ by
        have hx := congrArg eX (h (eX.symm x))
        change eX (eX.symm ((φ g₁) • eX (eX.symm x))) =
          eX (eX.symm ((φ g₂) • eX (eX.symm x))) at hx
        simpa using hx)⟩
    let evalAct (g' : G') (x' : X') : X' := g' • x'
    have heval_cont : Continuous evalAct :=
      continuous_pi fun _ ↦ continuous_id.smul continuous_const
    have heval_inj : Function.Injective evalAct := fun _ _ h ↦ eq_of_smul_eq_smul (congrFun h)
    have _ : T2Space G' := T2Space.of_injective_continuous heval_inj heval_cont
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    subst n
    exact admitsLieGroupStructure_of_continuousMulEquiv φ
      (nssLie G' (exists_noSmallSubgroups_neighborhood (m := m) (G := G') (X := X') hT (@hP)))

#print axioms hilbertSmith_of_small_inputs
end HSBridge
