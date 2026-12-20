module

public import DefinableGradient.DiskRowsBoth
public import DefinableGradient.RestrictedField

/-! # Inverting the base metric in the field estimates -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskRows
open Matrix OMinimal Formula Minimum DiskMetric

variable (C : Anchored) {y : Point C.m}

/-- Lemma 3.17 (lem:disk-rows), justify the inverse of the induced
metric from the injectivity of DP and the nonnegative added tensor. -/
theorem invertible_G (hy : y ∈ C.U) : IsUnit (C.G y).det := by
  have hp (x : Point C.m) (hx : x ≠ 0) : 0 < ⟪x,toEuclideanLin (C.G y) x⟫ := by
    rw [C.metricG y hy,map_add,LinearMap.add_apply,inner_add_right,C.metric y hy,
      ← frame_gram_form]
    apply add_pos_of_pos_of_nonneg
    · have hn := (norm_pos_iff.mpr hx).trans_le (Foot.position_lower C.toDisk hy x)
      have hne : (toEuclideanLin (jacobian C.P y) x).ofLp ≠ 0 :=
        fun h ↦ (norm_pos_iff.mp hn) (congrArg (WithLp.toLp 2) h)
      rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
      exact (C.flow.metric _ (C.position.1 hy)).2.dotProduct_mulVec_pos hne
    · change 0 ≤ ⟪x,chartAction _ x⟫
      rw [Foot.tensor_action,real_inner_smul_right,real_inner_comm (gradient C.a y) x]
      exact mul_self_nonneg _
  have hinj : Function.Injective (toEuclideanLin (C.G y)) := by
    intro x z he
    by_contra hne
    have h := hp (x-z) (sub_ne_zero.mpr hne)
    rw [map_sub,he,sub_self,inner_zero_right] at h
    exact lt_irrefl _ h
  apply (isUnit_iff_isUnit_det _).mp
  apply mulVec_injective_iff_isUnit.mp
  intro x z he
  exact congrArg WithLp.ofLp (hinj (a₁ := WithLp.toLp 2 x) (a₂ := WithLp.toLp 2 z)
    (congrArg (WithLp.toLp 2) he))

/-- Lemma 3.17 (lem:disk-rows, eq:disk:absorbed, eq:disk:aux-end),
recover the first component using the same τ for both estimates. -/
theorem first_bound (hy : y ∈ C.W) (c p : Point C.m) :
    ‖c + toEuclideanLin (C.G y)⁻¹ p‖ ≤ tau C * ‖toEuclideanLin (C.G y) c + p‖ := by
  have h : ‖toEuclideanLin (C.G y)⁻¹ (toEuclideanLin (C.G y) c + p)‖ ≤
      tau C * ‖toEuclideanLin (C.G y) c + p‖ :=
    Freezing.action ((tau_bound C).2 y hy) (toEuclideanLin (C.G y) c + p)
  rw [map_add,← Rotation.act_mul,nonsing_inv_mul _ (invertible_G C (C.baseW.1.1 hy)),
    Rotation.act_one] at h
  exact h

#print axioms invertible_G
#print axioms first_bound

end DefinableGradient.NormalChart.DiskRows
