module

public import DefinableGradient.DiskMetricPullback

/-! # Normalized transpose bounds from scaled directional estimates -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored) {y : Point C.m} {z : Point C.k}

/-- Lemma 3.16 (lem:disk-metric, eq:disk:pull), action of 𝔏 and
its transpose in base and disk coordinates. -/
theorem scale_action (c : Point C.m) (Z : Point C.k) :
    toEuclideanLin (scale C y)ᵀ (concatenate c Z) =
      concatenate ((C.a y)⁻¹ • c) (((C.a y)^2)⁻¹ • Z) := by
  apply ext_inner_left ℝ
  intro x
  obtain ⟨⟨b,q⟩,rfl⟩ := (unpack C.m C.k.val).symm.surjective x
  change ⟪concatenate b q,_⟫ = ⟪concatenate b q,_⟫
  rw [pair_transpose,scale,diagonal,map_smul toEuclideanLin,map_smul toEuclideanLin,
    LinearMap.smul_apply,LinearMap.smul_apply,Rotation.act_one,Rotation.act_one,
    Barrier.inner_concat,Barrier.inner_concat,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_right]

/-- Lemma 3.16 (lem:disk-metric, eq:disk:pull), turn an estimate
with |c| + a|Z| into the normalized transpose norm bound. -/
theorem scaled_transpose {d : ℕ} {F : Matrix (Fin d) (Fin (C.m + C.k.val)) ℝ}
    (hy : y ∈ C.U) {H : ℝ} (hh : 0 ≤ H)
    (h : ∀ c : Point C.m, ∀ Z : Point C.k,
      ‖toEuclideanLin F (concatenate c Z)‖ ≤ H * (‖c‖ + C.a y * ‖Z‖)) :
    ‖scale C y * Fᵀ‖ ≤ 2 * H * (C.a y)⁻¹ := by
  have ha := C.width.2.1 y hy
  have he : ‖scale C y * Fᵀ‖ = ‖F * (scale C y)ᵀ‖ := by
    rw [← l2_opNorm_conjTranspose (scale C y * Fᵀ),conjTranspose_eq_transpose_of_trivial,
      transpose_mul,transpose_transpose]
  rw [he,l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  obtain ⟨⟨c,Z⟩,rfl⟩ := (unpack C.m C.k.val).symm.surjective x
  change ‖toEuclideanLin _ (concatenate c Z)‖ ≤ _ * ‖concatenate c Z‖
  rw [rectangular_action,scale_action]
  refine (h _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (C.a y)⁻¹),
    Real.norm_of_nonneg (by positivity : 0 ≤ ((C.a y)^2)⁻¹),← mul_assoc (C.a y),
    show C.a y * ((C.a y)^2)⁻¹ = (C.a y)⁻¹ by field_simp,← mul_add]
  have hb := add_le_add (Fourth.norm_first c Z) (chart_second_bound c Z)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (inv_pos.mpr ha).le) hh).trans_eq (by ring)

#print axioms scale_action
#print axioms scaled_transpose

end DefinableGradient.NormalChart.DiskMetric
