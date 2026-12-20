module

public import DefinableGradient.DiskMetricHessian

/-! # The Hessian sum and Schwarz symmetry -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored) {y : Point C.m} {z : Point C.k}

/-- Lemma 3.16 (lem:disk-metric, eq:disk:cancel), the Hessian sum in
𝔖, contracted against b and c. -/
theorem S_pair (hy : y ∈ C.U) (b c : Point C.m) :
    ⟪b,toEuclideanLin (S C y z) c⟫ =
      gamma C (y,z) * ⟪b,fderiv ℝ (gradient C.a) y c⟫ -
      ⟪fderiv ℝ (fderiv ℝ C.P) y c b,chartAction (C.M (C.P y)) (w C (y,z))⟫ := by
  have hp := ((Foot.graph_regular C.toDisk).1.of_le
    (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt (C.base.1.mem_nhds hy)
  rw [S,map_sub,LinearMap.sub_apply,inner_sub_right,map_smul,LinearMap.smul_apply,
    real_inner_smul_right,map_sum,LinearMap.sum_apply,inner_sum]
  refine congrArg₂ (· - ·) ?_ ?_
  · rw [jacobian,LinearEquiv.apply_symm_apply]
    rfl
  · rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [map_smul,LinearMap.smul_apply,real_inner_smul_right,hessian_component hp,
      Real.inner_apply,mul_comm]

/-- Lemma 3.16 (lem:disk-metric, eq:disk:cancel), Schwarz's theorem
for the width and graph gives the symmetry 𝔖 = 𝔖ᵀ. -/
theorem S_symmetric (hy : y ∈ C.U) : S C y z = (S C y z)ᵀ := by
  have hn := C.base.1.mem_nhds hy
  have hp := ((Foot.graph_regular C.toDisk).1.of_le
    (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt hn
  have ha := (C.width.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt hn
  have hg (b c : Point C.m) :
      ⟪b,fderiv ℝ (gradient C.a) y c⟫ = fderiv ℝ (fderiv ℝ C.a) y c b := by
    simpa only [jacobian,LinearEquiv.apply_symm_apply,ContinuousLinearMap.coe_coe]
      using hessian_pair ha b c
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro c
  apply ext_inner_left ℝ
  intro b
  rw [pair_transpose,real_inner_comm c _,S_pair C hy,S_pair C hy,hg,hg,
    (ha.isSymmSndFDerivAt (by simp)).eq c b,(hp.isSymmSndFDerivAt (by simp)).eq c b]

#print axioms S_pair
#print axioms S_symmetric

end DefinableGradient.NormalChart.DiskMetric
