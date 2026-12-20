module

public import DefinableGradient.ReturnHeightMetricSelection

/-! # Dual norm in the two physical coordinate blocks -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Height
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands InnerProductSpace

variable {C : Width} {q : ℕ} {W : Set (Point C.m)} {b τ l ρ H : ℝ}
  {φ : (Point C.m × ℝ) × ℝ → Point q} {O : Set (Point C.m × ℝ)} {i : Fin q}
  {ξ : Point C.m} {u θ ψ : Point C.m → ℝ} {v s : ℝ}

/-- Lemma 6.6 (nri:height, eq:height-metric). Separate the horizontal
and scalar blocks of the dual norm. Use the inverse metric bound on
the first block and the ordinary absolute value on the second. -/
theorem dual_le (hH : 1 ≤ H) (hg : ‖(C.g ξ)⁻¹‖ ≤ H) (x : Point C.m) (r : ℝ) :
    dual C ξ (concatenate x (singletonCoord r)) ≤ Real.sqrt H * ‖x‖ + |r| := by
  have h₀ := zero_le_one.trans hH
  have h₁ : ⟪x,toEuclideanLin (C.g ξ)⁻¹ x⟫ ≤ (Real.sqrt H * ‖x‖)^2 := by
    calc
      _ ≤ ‖x‖ * ‖toEuclideanLin (C.g ξ)⁻¹ x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (H * ‖x‖) := mul_le_mul_of_nonneg_left
        ((l2_opNorm_mulVec (C.g ξ)⁻¹ x.ofLp).trans
          (mul_le_mul_of_nonneg_right hg (norm_nonneg x))) (norm_nonneg x)
      _ = _ := by rw [mul_pow,Real.sq_sqrt h₀]; ring
  have h₂ : ‖singletonCoord r‖ = |r| := Barrier.scalarIsometry.norm_map r
  rw [dual,DiskMetric.diagonal,Rotation.act_one,Barrier.inner_concat,real_inner_self_eq_norm_sq,h₂]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,(add_le_add_left h₁ _).trans ?_⟩
  rw [add_sq]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

/-- Lemma 6.6 (nri:height, eq:height-metric). Insert the two physical
partial derivatives into the dual norm estimate. -/
theorem coordinate_bound (hH : 1 ≤ H) (hg : ‖(C.g ξ)⁻¹‖ ≤ H)
    (ha : 0 < C.a ξ) (hv : 0 ≤ v) (f : Point C.m → ℝ) (r : ℝ) :
    dual C ξ (concatenate (gradient f ξ - (v * (C.a ξ)⁻¹ * r) • gradient C.a ξ)
      (singletonCoord ((C.a ξ)⁻¹ * r))) ≤
    Real.sqrt H * (‖fderiv ℝ f ξ‖ + v * (C.a ξ)⁻¹ * |r| * ‖fderiv ℝ C.a ξ‖) +
      (C.a ξ)⁻¹ * |r| := by
  refine (dual_le hH hg _ _).trans ?_
  rw [abs_mul,abs_of_pos (inv_pos.mpr ha)]
  refine add_le_add_left (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq ?_)
    (Real.sqrt_nonneg _)) _
  have hn (g : Point C.m → ℝ) : ‖gradient g ξ‖ = ‖fderiv ℝ g ξ‖ := by
    rw [← (toDual ℝ (Point C.m)).norm_map,toDual_gradient]
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ v * (C.a ξ)⁻¹ by positivity),
    hn,hn]

#print axioms dual_le
#print axioms coordinate_bound

end DefinableGradient.Return.Height
