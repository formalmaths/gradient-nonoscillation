module

public import DefinableGradient.DiskMetricPull

/-! # Changing the graph metric in the product pullback -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:product), changing only
the first diagonal block costs at most the norm of its change. -/
theorem A_difference (u y : Point C.m)
    (x : Point ((dim C.m C.k).val + C.k.val)) :
    ‖toEuclideanLin (A C u - A C y) x‖ ≤ ‖C.M (C.P u) - C.M (C.P y)‖ * ‖x‖ := by
  obtain ⟨⟨p,q⟩,rfl⟩ := (unpack (dim C.m C.k).val C.k.val).symm.surjective x
  change ‖toEuclideanLin _ (concatenate p q)‖ ≤ _ * ‖concatenate p q‖
  rw [map_sub,LinearMap.sub_apply,A,A,diagonal,diagonal,Fourth.cat_sub,sub_self]
  have he (v : Point (dim C.m C.k)) : ‖concatenate v (0 : Point C.k)‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),Fourth.norm_cat,norm_zero,
      zero_pow (by decide : 2 ≠ 0),add_zero]
  rw [he,← LinearMap.sub_apply,← map_sub]
  exact (chart_action_bound _ p).trans
    (mul_le_mul_of_nonneg_left (Fourth.norm_first _ _) (norm_nonneg _))

/-- Lemma 3.16 (lem:disk-metric, eq:disk:product), replace the
auxiliary metric by the one at the foot using eq:disk:pull. -/
theorem replacement {y} (hy : y ∈ C.W) {z} (hz : z ∈ C.D) (c : Point C.m) (Z : Point C.k)
    {P H : ℝ} (hp : 0 < P) (hh : 0 < H)
    (hm : (C.a y)⁻¹ * ‖C.M (C.P (C.b (y, z))) - C.M (C.P y)‖ ≤ H * ‖y‖ ^ ((C.β : ℝ) - 1))
    (ht : ‖scale C y * (auxiliary C y z)ᵀ‖ ≤ P * (C.a y)⁻¹)
    (hd : ‖toEuclideanLin (auxiliary C y z) (concatenate c Z)‖ ≤ P * (‖c‖ + C.a y * ‖Z‖)) :
    let D := auxiliary C y z
    ‖toEuclideanLin (scale C y * (B C y z - Dᵀ * A C y * D)) (concatenate c Z)‖ ≤
      P * H * P * (‖y‖ ^ ((C.β : ℝ) - 1) * ‖c‖ + (C.a y * ‖y‖ ^ ((C.β : ℝ) - 1)) * ‖Z‖) := by
  have ha := C.width.2.1 y (C.baseW.1.1 hy)
  let D := auxiliary C y z
  let x := toEuclideanLin D (concatenate c Z)
  let M := A C (C.b (y,z)) - A C y
  have h := Freezing.action ht (toEuclideanLin M x)
  have hi := h.trans (mul_le_mul_of_nonneg_left
    (A_difference C (C.b (y,z)) y x) (by positivity))
  rw [mul_assoc,← mul_assoc (C.a y)⁻¹] at hi
  have hχ := Real.rpow_nonneg (norm_nonneg y) ((C.β : ℝ) - 1)
  have hl := hi.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hm hd (norm_nonneg _) (by positivity)) hp.le)
  dsimp only
  rw [product_pullback C hy hz,← Matrix.sub_mul,← Matrix.mul_sub,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,rectangular_action,rectangular_action]
  exact hl.trans_eq (by ring)

#print axioms A_difference
#print axioms replacement

end DefinableGradient.NormalChart.DiskMetric
