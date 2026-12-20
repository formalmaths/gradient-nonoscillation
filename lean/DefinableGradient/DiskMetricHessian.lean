module

public import DefinableGradient.DiskMetricPerpendicular

/-! # The component Hessians in the symmetric remainder -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable {m d : ℕ} {y : Point m}

/-- Lemma 3.16 (lem:disk-metric, eq:disk:remainder), the Hessian
matrix acts by the derivative of the gradient. -/
theorem hessian_pair {f : Point m → ℝ} (hf : ContDiffAt ℝ 2 f y) (b c : Point m) :
    ⟪b,toEuclideanLin (jacobian (gradient f) y) c⟫ = fderiv ℝ (fderiv ℝ f) y c b := by
  let T := (InnerProductSpace.toDual ℝ (Point m)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he : fderiv ℝ (gradient f) y c = T (fderiv ℝ (fderiv ℝ f) y c) :=
    DFunLike.congr_fun (T.hasFDerivAt.comp y hd.hasFDerivAt).fderiv c
  rw [jacobian,LinearEquiv.apply_symm_apply,ContinuousLinearMap.coe_coe,he,real_inner_comm]
  exact DFunLike.congr_fun ((InnerProductSpace.toDual ℝ (Point m)).apply_symm_apply _) b

/-- Lemma 3.16 (lem:disk-metric, eq:disk:remainder), taking a
component commutes with the second derivative of the graph. -/
theorem hessian_component {P : Point m → Point d} (hp : ContDiffAt ℝ 2 P y)
    (i : Fin d) (b c : Point m) :
    ⟪b,toEuclideanLin (jacobian (gradient (fun x ↦ P x i)) y) c⟫ =
      fderiv ℝ (fderiv ℝ P) y c b i := by
  let T := (EuclideanSpace.proj i : Point d →L[ℝ] ℝ)
  let f := fun x ↦ P x i
  have hf : ContDiffAt ℝ 2 f y := T.contDiff.contDiffAt.comp y hp
  rw [hessian_pair hf]
  have hd := (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd' := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h := T.hasFDerivAt.comp y (Freezing.evaluation hd.hasFDerivAt b)
  have h' := hd'.hasFDerivAt.clm_apply (hasFDerivAt_const b y)
  have he := h'.unique (h.congr_of_eventuallyEq (by
    filter_upwards [hp.eventually (by norm_num)] with u hu
    exact DFunLike.congr_fun (T.hasFDerivAt.comp u
      (hu.differentiableAt (by norm_num)).hasFDerivAt).fderiv b))
  simp only [ContinuousLinearMap.comp_zero,zero_add] at he
  exact DFunLike.congr_fun he c

#print axioms hessian_pair
#print axioms hessian_component

end DefinableGradient.NormalChart.DiskMetric
