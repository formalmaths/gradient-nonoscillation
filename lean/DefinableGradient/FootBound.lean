module

public import DefinableGradient.FootJacobian

/-! # Bounds for the chord and the rank-one correction -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:jac-uniform), the Lipschitz
graph bounds the chord on the entire closed unit displacement ball. -/
theorem chord_bound
    (hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y, z, u) = (y, C.a y, gradient C.a y, z, u)) :
    ∃ B : ℝ, 0 < B ∧ ∀ y ∈ base C, ∀ z ∈ enlarged C, ∀ s ∈ closedUnit C,
      ‖chord C ι ((y, z), s)‖ ≤ B := by
  obtain ⟨K,hK⟩ := C.graph.2.2
  refine ⟨1 + K,by positivity,fun y hy z hz s hs ↦ ?_⟩
  have hs' : s ∈ displacements C := Metric.closedBall_subset_ball one_lt_two hs
  have hu := (domain C).2.2 _ hy _ hs'
  have he := (equations C ι hi (p := ((y,z),s)) ⟨⟨hy,hz⟩,hs'⟩).1
  have h₁ := shift_mem C hy.1 hs
  rw [Metric.mem_closedBall,dist_eq_norm] at h₁
  have ha := C.width.2.1 _ hy.1
  have h₂ := hK.dist_le_mul _ hu _ hy.1
  rw [dist_eq_norm,dist_eq_norm] at h₂
  dsimp only at he
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha]
  rw [C.position.2 _ hu,C.position.2 _ hy.1]
  let u := shift C y s
  change ‖concatenate u (C.h u) - concatenate y (C.h y)‖ ≤ _
  rw [Fourth.cat_sub,← sq_le_sq₀ (norm_nonneg _) (by positivity),Fourth.norm_cat]
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left h₁ K.coe_nonneg)
  have h₄ := (sq_le_sq₀ (norm_nonneg _) ha.le).mpr h₁
  have h₅ := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h₃
  unfold u
  nlinarith only [h₄,h₅,mul_nonneg K.coe_nonneg (sq_nonneg (C.a y))]

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:jac-uniform), bound the
rank-one correction of the tangent transpose. -/
theorem tensor_bound {m d : ℕ} (p : Point m) (w : Point d) :
    ‖vecMulVec p.ofLp w.ofLp‖ ≤ ‖p‖ * ‖w‖ := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖chartAction (vecMulVec p.ofLp w.ofLp) x‖ ≤ _
  rw [tensor_action,norm_smul,Real.norm_eq_abs,mul_comm _ ‖p‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (norm_nonneg _)

/-- Lemma 3.13 (nri:glorder:dual), operator norm of a Jacobian difference. -/
theorem jac_sub_norm {m d : ℕ} (P : Point m → Point d) (u y : Point m) :
    ‖jacobian P u - jacobian P y‖ = ‖fderiv ℝ P u - fderiv ℝ P y‖ := by
  rw [l2_opNorm_def]
  change ‖(toEuclideanLin (jacobian P u - jacobian P y)).toContinuousLinearMap‖ = _
  rw [map_sub,jacobian,jacobian,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  rfl

#print axioms chord_bound
#print axioms tensor_bound
#print axioms jac_sub_norm

end DefinableGradient.NormalChart.Foot
