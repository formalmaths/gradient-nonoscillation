module

public import DefinableGradient.DiskMetricProductEstimate

/-! # Removing the radial contribution in the metric error -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

/-- Lemma 3.16 (lem:disk-metric, eq:disk:shape), the projection π₀
used in Lemma 3.11, with its specified value at zero. -/
def perp {k : ℕ} (u : Point k) : Mat k :=
  open Classical in
  if u = 0 then 0 else 1 - ‖u‖ ^ (-2 : ℝ) • vecMulVec u.ofLp u.ofLp

/-- Lemma 3.16 (lem:disk-metric, eq:disk:shape), the projection
annihilates its radial direction and contracts all vectors. -/
theorem perpendicular_bound {k : ℕ} (u q : Point k) :
    toEuclideanLin (perp u) u = 0 ∧ ‖toEuclideanLin (perp u) q‖ ≤ ‖q‖ := by
  by_cases hu : u = 0
  · simp [perp,hu]
  have hp : perp u = 1 - ‖u‖ ^ (-2 : ℝ) • vecMulVec u.ofLp u.ofLp := by simp [perp,hu]
  have hn := norm_pos_iff.mpr hu
  have he (x : Point k) : toEuclideanLin (perp u) x =
      x - ((‖u‖ ^ 2)⁻¹ * ⟪u,x⟫) • u := by
    have h : toEuclideanLin (vecMulVec u.ofLp u.ofLp) x = ⟪u,x⟫ • u := Foot.tensor_action _ _ _
    rw [hp,Real.rpow_neg (norm_nonneg _),Real.rpow_two,map_sub,LinearMap.sub_apply,
      Rotation.act_one,map_smul,LinearMap.smul_apply,h,smul_smul]
  constructor
  · rw [he,real_inner_self_eq_norm_sq,inv_mul_cancel₀ (by positivity),one_smul,sub_self]
  · let p := toEuclideanLin (perp u) q
    have h₁ : ⟪u,p⟫ = 0 := by
      unfold p
      rw [he,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
        mul_right_comm,inv_mul_cancel₀ (by positivity),one_mul,sub_self]
    have h₂ : ‖p‖ ^ 2 = ⟪q,p⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rw 1 [show p = _ from he q]
      rw [inner_sub_left,real_inner_smul_left,h₁,mul_zero,sub_zero]
    by_cases hz : p = 0
    · change ‖p‖ ≤ _
      rw [hz,norm_zero]
      exact norm_nonneg _
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
    change ‖p‖ * ‖p‖ ≤ _
    rw [← sq,h₂]
    exact real_inner_le_norm _ _

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:shape), the radial width
derivative disappears, leaving only the scaled projection of Z. -/
theorem normal_projection {y} (hy : y ∈ C.U) (z : Point C.k) (c : Point C.m) (Z : Point C.k) :
    ‖toEuclideanLin (perp (C.a y • z)) (normal C (y, z) c Z)‖ ≤ C.a y * ‖Z‖ := by
  have ha := C.width.2.1 y hy
  obtain ⟨he,hb⟩ := perpendicular_bound (C.a y • z) (C.a y • Z)
  rw [map_smul] at he
  have hz := (smul_eq_zero.mp he).resolve_left ha.ne'
  rw [normal,map_add,map_smul _ (fderiv ℝ C.a y c),hz,smul_zero,add_zero]
  rwa [norm_smul,Real.norm_of_nonneg ha.le] at hb

#print axioms perp
#print axioms perpendicular_bound
#print axioms normal_projection

end DefinableGradient.NormalChart.DiskMetric
