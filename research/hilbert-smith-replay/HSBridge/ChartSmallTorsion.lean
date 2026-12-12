import HSBridge.Newman

/-! A chart-uniform torsion obstruction for the compact-image route.
Uses @longvvy's local and global Newman lemmas (PR #225517). -/

namespace OMA.GeneralHS
open Set Function

theorem chart_small_implies_torsion_free {m : ℕ} {X G : Type*}
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X]
    [Group G] [TopologicalSpace G] [MulAction G X] [ContinuousSMul G X] [FaithfulSMul G X]
    (ψ : OpenPartialHomeomorph X (Fin (m + 1) → ℝ))
    (htarg : Metric.closedBall (0 : Fin (m + 1) → ℝ) 4 ⊆ ψ.target)
    (hsmall : ∀ (g : G) (y : Fin (m + 1) → ℝ), y ∈ Metric.closedBall 0 3 →
      g • ψ.symm y ∈ ψ.source ∧ dist (ψ (g • ψ.symm y)) y < 1 / 10) :
    ∀ a : G, IsOfFinOrder a → a = 1 := by
  classical
  intro a ha
  by_contra hne
  let d := orderOf a
  have hdpos : 0 < d := ha.orderOf_pos
  have hdne : d ≠ 1 := fun h => hne (orderOf_eq_one_iff.mp h)
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hdne
  letI : Fact p.Prime := ⟨hp⟩
  let e : G := a ^ (d / p)
  have he_ne : e ≠ 1 := by
    intro he
    have hdiv : d ∣ d / p := orderOf_dvd_of_pow_eq_one he
    have hquot : 0 < d / p := Nat.div_pos (Nat.le_of_dvd hdpos hdvd) hp.pos
    exact (Nat.not_le_of_lt (Nat.div_lt_self hdpos hp.one_lt)) (Nat.le_of_dvd hquot hdiv)
  have hep : e ^ p = 1 := by
    change (a ^ (d / p)) ^ p = 1
    rw [← pow_mul, Nat.div_mul_cancel hdvd]
    exact pow_orderOf_eq_one a
  let T : X ≃ₜ X :=
    { toEquiv := MulAction.toPerm e
      continuous_toFun := continuous_const_smul e
      continuous_invFun := continuous_const_smul e⁻¹ }
  have hit : ∀ k : ℕ, ∀ x : X, (T : X → X)^[k] x = (e ^ k) • x := by
    intro k; induction k with
    | zero => intro x; simp
    | succ k ih =>
        intro x
        rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]
        rfl
  have hTp : (T : X → X)^[p] = id := by
    funext x
    rw [hit, hep, one_smul]
    rfl
  have hloc := NewmanProof.local_newman T hTp ψ htarg
    (fun k y hy => by rw [hit]; exact hsmall (e ^ k.val) y hy)
  have hz4 : (0 : Fin (m + 1) → ℝ) ∈ Metric.closedBall 0 4 :=
    Metric.mem_closedBall_self (by norm_num)
  have hzero := htarg hz4
  have hfix : (interior {x : X | T x = x}).Nonempty := by
    refine ⟨ψ.symm 0, mem_interior.mpr ⟨ψ.source ∩ ψ ⁻¹' Metric.ball 0 1, ?_, ?_, ?_⟩⟩
    · intro x hx
      have hh := hloc (ψ x) hx.2
      rw [ψ.left_inv hx.1] at hh
      exact hh
    · exact ψ.continuousOn.isOpen_inter_preimage ψ.open_source Metric.isOpen_ball
    · exact ⟨ψ.map_target hzero, by simp [ψ.right_inv hzero]⟩
  have hglob := NewmanProof.global_newman (m := m) T hTp hfix
  apply he_ne
  apply eq_of_smul_eq_smul (α := X)
  intro x
  have ht : T x = e • x := by
    simpa only [Function.iterate_one, pow_one] using hit 1 x
  exact ht.symm.trans ((hglob x).trans (one_smul G x).symm)

#print axioms chart_small_implies_torsion_free
end OMA.GeneralHS
