import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Bases
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Connected.Clopen
namespace HSBridge
theorem secondCountable_iUnion_open {X : Type*} [TopologicalSpace X] {ι : Type*} [Countable ι]
    {V : ι → Set X} (hV_open : ∀ i, IsOpen (V i))
    (hV_sc : ∀ i, SecondCountableTopology (V i)) :
    SecondCountableTopology (⋃ i, V i : Set X) := by
  let W : Set X := ⋃ i, V i
  let C_fam : ∀ i : ι, Set (Set W) := fun i ↦
    (fun s : Set (V i) ↦ (Subtype.val : W → X) ⁻¹' ((Subtype.val : V i → X) '' s)) ''
      (@TopologicalSpace.countableBasis (V i) _ (hV_sc i))
  let C : Set (Set W) := ⋃ i : ι, C_fam i
  have hC_count : C.Countable :=
    Set.countable_iUnion (fun i ↦
      (@TopologicalSpace.countable_countableBasis (V i) _ (hV_sc i)).image _)
  have hC_basis : TopologicalSpace.IsTopologicalBasis C := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro u hu
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
      obtain ⟨s, hs, rfl⟩ := hi
      have hs_open : IsOpen s :=
        @TopologicalSpace.isOpen_of_mem_countableBasis (V i) _ (hV_sc i) s hs
      have himg_open : IsOpen ((Subtype.val : V i → X) '' s) :=
        (hV_open i).isOpenMap_subtype_val s hs_open
      exact himg_open.preimage continuous_subtype_val
    · intro w O hwO hO_open
      obtain ⟨O_X, hOX_open, rfl⟩ := isOpen_induced_iff.mp hO_open
      obtain ⟨i, hwi⟩ := Set.mem_iUnion.mp w.2
      let w_i : V i := ⟨w.1, hwi⟩
      let O_i : Set (V i) := (Subtype.val : V i → X) ⁻¹' O_X
      have hOi_open : IsOpen O_i := hOX_open.preimage continuous_subtype_val
      have hwi_Oi : w_i ∈ O_i := hwO
      have hbasis_i := @TopologicalSpace.isBasis_countableBasis (V i) _ (hV_sc i)
      obtain ⟨s, hs_B, hwi_s, hs_sub⟩ :=
        hbasis_i.mem_nhds_iff.mp (hOi_open.mem_nhds hwi_Oi)
      refine ⟨(Subtype.val : W → X) ⁻¹' ((Subtype.val : V i → X) '' s),
        Set.mem_iUnion.mpr ⟨i, s, hs_B, rfl⟩, ⟨w_i, hwi_s, rfl⟩, ?_⟩
      rintro z ⟨z_i, hzi_s, hzi_eq⟩
      change z.1 ∈ O_X
      rw [← hzi_eq]
      exact hs_sub hzi_s
  exact @TopologicalSpace.IsTopologicalBasis.secondCountableTopology W _ C hC_basis hC_count

theorem secondCountable_union_open {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA_open : IsOpen A) (hB_open : IsOpen B)
    (hA_sc : SecondCountableTopology A) (hB_sc : SecondCountableTopology B) :
    SecondCountableTopology (A ∪ B : Set X) := by
  have heq : A ∪ B = ⋃ b : Bool, (if b then A else B) := by
    ext x; simp only [Set.mem_union, Set.mem_iUnion, Bool.exists_bool]; exact or_comm
  rw [heq]
  refine secondCountable_iUnion_open (fun b ↦ ?_) (fun b ↦ ?_)
  · cases b <;> assumption
  · cases b <;> assumption

theorem exists_open_connected_secondCountable_nhds {X : Type*} [TopologicalSpace X] (n : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (x : X) :
    ∃ B : Set X, IsOpen B ∧ IsConnected B ∧ SecondCountableTopology B ∧ x ∈ B := by
  let e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hx : x ∈ e.source := mem_chart_source (EuclideanSpace ℝ (Fin n)) x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
  let b : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball (e x) r
  let B : Set X := e.source ∩ e ⁻¹' b
  have hB_open : IsOpen B := e.isOpen_inter_preimage Metric.isOpen_ball
  have hxB : x ∈ B := ⟨hx, Metric.mem_ball_self hr⟩
  have hB_eq_img : B = e.symm '' b := by
    ext z
    constructor
    · rintro ⟨hz_src, hz_b⟩
      exact ⟨e z, hz_b, e.left_inv hz_src⟩
    · rintro ⟨y, hy_b, rfl⟩
      have hy_t : y ∈ e.target := hball hy_b
      exact ⟨e.map_target hy_t, by rw [Set.mem_preimage, e.right_inv hy_t]; exact hy_b⟩
  have hb_conn : IsConnected b :=
    (convex_ball (e x) r).isConnected ⟨e x, Metric.mem_ball_self hr⟩
  have hB_conn : IsConnected B := by
    rw [hB_eq_img]
    exact hb_conn.image e.symm (e.continuousOn_invFun.mono hball)
  let hhomeo : B ≃ₜ b :=
    { toFun := fun z ↦ ⟨e z.1, z.2.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, e.map_target (hball y.2), by
        rw [Set.mem_preimage, e.right_inv (hball y.2)]
        exact y.2⟩
      left_inv := fun z ↦ Subtype.ext (e.left_inv z.2.1)
      right_inv := fun y ↦ Subtype.ext (e.right_inv (hball y.2))
      continuous_toFun :=
        (e.continuousOn.comp_continuous continuous_subtype_val (fun z ↦ z.2.1)).subtype_mk _
      continuous_invFun :=
        (e.continuousOn_invFun.comp_continuous continuous_subtype_val
          (fun y ↦ hball y.2)).subtype_mk _ }
  have hB_sc : SecondCountableTopology B := by
    convert TopologicalSpace.secondCountableTopology_induced B b hhomeo
    exact hhomeo.isInducing.eq_induced
  exact ⟨B, hB_open, hB_conn, hB_sc, hxB⟩

theorem exists_open_connected_secondCountable_pair {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (x₀ y : X) :
    ∃ V : Set X, IsOpen V ∧ IsConnected V ∧ SecondCountableTopology V ∧ x₀ ∈ V ∧ y ∈ V := by
  let S : Set X :=
    {z : X | ∃ V : Set X, IsOpen V ∧ IsConnected V ∧ SecondCountableTopology V ∧ x₀ ∈ V ∧ z ∈ V}
  have hx₀S : x₀ ∈ S := by
    obtain ⟨B, hBo, hBc, hBsc, hx₀B⟩ := exists_open_connected_secondCountable_nhds n x₀
    exact ⟨B, hBo, hBc, hBsc, hx₀B, hx₀B⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro z ⟨V, hVo, hVc, hVsc, hx₀V, hzV⟩
    obtain ⟨B, hBo, hBc, hBsc, hzB⟩ := exists_open_connected_secondCountable_nhds n z
    refine ⟨B, ?_, hBo, hzB⟩
    intro w hwB
    have hunion_eq : V ∪ B = ⋃ b : Bool, (if b then V else B) := by
      ext u; simp only [Set.mem_union, Set.mem_iUnion, Bool.exists_bool]; exact or_comm
    have hunion_pre : IsPreconnected (V ∪ B) := by
      rw [hunion_eq]
      refine isPreconnected_iUnion ⟨z, Set.mem_iInter.mpr (fun b ↦ ?_)⟩ (fun b ↦ ?_)
      · cases b <;> assumption
      · cases b
        · exact hBc.isPreconnected
        · exact hVc.isPreconnected
    exact ⟨V ∪ B, hVo.union hBo, ⟨⟨x₀, Or.inl hx₀V⟩, hunion_pre⟩,
      secondCountable_union_open hVo hBo hVsc hBsc, Or.inl hx₀V, Or.inr hwB⟩
  have hSc_open : IsOpen Sᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro z hzSc
    obtain ⟨B, hBo, hBc, hBsc, hzB⟩ := exists_open_connected_secondCountable_nhds n z
    refine ⟨B, ?_, hBo, hzB⟩
    intro w hwB hwS
    obtain ⟨V, hVo, hVc, hVsc, hx₀V, hwV⟩ := hwS
    have hunion_eq : V ∪ B = ⋃ b : Bool, (if b then V else B) := by
      ext u; simp only [Set.mem_union, Set.mem_iUnion, Bool.exists_bool]; exact or_comm
    have hunion_pre : IsPreconnected (V ∪ B) := by
      rw [hunion_eq]
      refine isPreconnected_iUnion ⟨w, Set.mem_iInter.mpr (fun b ↦ ?_)⟩ (fun b ↦ ?_)
      · cases b <;> assumption
      · cases b
        · exact hBc.isPreconnected
        · exact hVc.isPreconnected
    exact hzSc ⟨V ∪ B, hVo.union hBo, ⟨⟨x₀, Or.inl hx₀V⟩, hunion_pre⟩,
      secondCountable_union_open hVo hBo hVsc hBsc, Or.inl hx₀V, Or.inr hzB⟩
  have hS_clopen : IsClopen S := ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩
  have hS_univ : S = Set.univ := hS_clopen.eq_univ ⟨x₀, hx₀S⟩
  have hyS : y ∈ S := by rw [hS_univ]; trivial
  exact hyS

end HSBridge
