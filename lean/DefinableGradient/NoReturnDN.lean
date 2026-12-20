module

public import DefinableGradient.NoReturnField

/-! # Definability of the norm of the matrix-valued derivative -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Barrier.NoReturn
open NormalChart OMinimal Formula Minimum

open Matrix
variable {S : OMinimal} {d k m : ℕ} {U : Set (Point m)}
  {N : Point m → Matrix (Fin d) (Fin k) ℝ}

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:fiber-error), the derivative in flattened coordinates. -/
theorem frame_jacobian (hd : 0 < d) (hk : 0 < k) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 1 N U) (hn : S.DefMap U (flatten ∘ N)) :
    S.DefMap U (flatten ∘ jacobian (flatten ∘ N)) ∧
    ∀ x ∈ U, ∀ u, unflat d k (toEuclideanLin (jacobian (flatten ∘ N) x) u) =
      fderiv ℝ N x u := by
  let L : Matrix (Fin d) (Fin k) ℝ →ₗ[ℝ] Point (d*k) :=
    { toFun := flatten
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨RankAux.jacobian_def (Nat.mul_pos hd hk) ho hn
    (L.toContinuousLinearMap.contDiff.comp_contDiffOn hc),?_⟩
  intro x hx u
  have he := L.toContinuousLinearMap.hasFDerivAt.comp x
    ((hc.contDiffAt (ho.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have h : fderiv ℝ (flatten ∘ N) x u = flatten (fderiv ℝ N x u) :=
    DFunLike.congr_fun he.fderiv u
  simp only [jacobian,LinearEquiv.apply_symm_apply,ContinuousLinearMap.coe_coe,h,unflat_flatten]

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:fiber-error). Test the norm of DN as an operator
into matrices with the Euclidean operator norm, without replacing it by
the norm of its flattened Jacobian. -/
theorem dn_def (hd : 0 < d) (hk : 0 < k) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 1 N U) (hn : S.DefMap U (flatten ∘ N)) :
    S.DefScalar U (fun x ↦ ‖fderiv ℝ N x‖) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact RankAux.point_def _ _ _
  obtain ⟨hj,he⟩ := frame_jacobian hd hk ho hc hn
  apply by_bounds
  intro n hn' x r hx hr
  let q := d*k*m
  have hq : 0 < q := Nat.mul_pos (Nat.mul_pos hd hk) hm
  have ht : Test S (fun z ↦ ∃ v : Point q,
      (x z ∈ U ∧ v = flatten (jacobian (flatten ∘ N) (x z))) ∧ 0 ≤ r z ∧
      ∀ u : Point m, ‖u‖ ^ 2 = 1 → ‖unflat d k (toEuclideanLin (unflat (d*k) m v) u)‖ ≤ r z) := by
    apply exists_point hn' hq
    refine Test.conj (InverseGraph.map_test (Nat.add_pos_right _ hq) hq hj
      (hx.lift _) (second _ _)) (((Formula.const 0).le (hr.lift _) S).conj ?_)
    apply all_points (Nat.add_pos_right _ hq) hm
    exact both ((second _ _).sq.eq (Formula.const 1) S)
      (op_bound_test (Nat.add_pos_right _ hm) hk (a := d)
        (action_terms (a := d*k) (b := m) ((second n q).lift _) (second _ _))
        ((hr.lift _).lift _) S)
  apply iff_test ht
  intro z
  constructor
  · rintro ⟨_,⟨hz,rfl⟩,hr',hu⟩
    refine ⟨hz,ContinuousLinearMap.opNorm_le_of_unit_norm hr' (fun u h ↦ ?_)⟩
    have h' := hu u (by rw [h,one_pow])
    rwa [unflat_flatten,he _ hz] at h'
  · rintro ⟨hz,hl⟩
    refine ⟨_,⟨hz,rfl⟩,(norm_nonneg _).trans hl,fun u hu ↦ ?_⟩
    have h : ‖u‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rwa [one_pow])
    rw [unflat_flatten,he _ hz]
    exact ((fderiv ℝ N (x z)).le_opNorm u).trans (by rwa [h,mul_one])

#print axioms frame_jacobian
#print axioms dn_def

end DefinableGradient.Barrier.NoReturn
