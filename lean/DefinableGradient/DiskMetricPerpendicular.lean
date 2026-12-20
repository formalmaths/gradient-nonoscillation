module

public import DefinableGradient.DiskMetricVertical

/-! # The perpendicular disk derivative -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored) {y : Point C.m} {z : Point C.k}

/-- Lemma 3.16 (lem:disk-metric, eq:disk:aux-rows), the derivatives of
v on the two slices and in a general direction. -/
theorem v_derivatives (hy : y ∈ C.W) (hz : z ∈ C.D) (c : Point C.m) (Z : Point C.k) :
    fderiv ℝ (fun x ↦ v C (x, z)) y c =
        concatenate (fderiv ℝ (fun x ↦ w C (x, z)) y c) (0 : Point C.k) ∧
    fderiv ℝ (fun r ↦ v C (y, r)) z Z =
        concatenate (fderiv ℝ (fun r ↦ w C (y, r)) z Z) Z ∧
    fderiv ℝ (v C) (y, z) (c, Z) = concatenate (fderiv ℝ (w C) (y, z) (c, Z)) Z := by
  have hn := (ProfileJet.lift_regular C).1.mem_nhds (show (y,z) ∈ C.W ×ˢ C.D from ⟨hy,hz⟩)
  have hw := ((smooth C).1.contDiffAt hn).differentiableAt (by norm_num)
  have hY : DifferentiableAt ℝ (fun x ↦ (x,z)) y :=
    differentiableAt_id.prodMk (differentiableAt_const z)
  have hZ : DifferentiableAt ℝ (fun r ↦ (y,r)) z :=
    (differentiableAt_const y).prodMk differentiableAt_id
  let T := (unpack (dim C.m C.k).val C.k.val).symm.toContinuousLinearMap
  have h₁ := (hw.comp y hY).hasFDerivAt.prodMk (hasFDerivAt_const z y)
  have h₂ := (hw.comp z hZ).hasFDerivAt.prodMk (hasFDerivAt_id z)
  have h₃ := hw.hasFDerivAt.prodMk (differentiableAt_snd.hasFDerivAt)
  refine ⟨DFunLike.congr_fun (T.hasFDerivAt.comp y h₁).fderiv c,
    DFunLike.congr_fun (T.hasFDerivAt.comp z h₂).fderiv Z,?_⟩
  have he : fderiv ℝ (v C) (y,z) (c,Z) =
      concatenate (fderiv ℝ (w C) (y,z) (c,Z)) (fderiv ℝ Prod.snd (y,z) (c,Z)) :=
    DFunLike.congr_fun (T.hasFDerivAt.comp (y,z) h₃).fderiv _
  rw [he,fderiv_snd]
  rfl

/-- Lemma 3.16 (lem:disk-metric), the cancellation after differentiating
eq:disk:orthogonal on the disk. -/
theorem perpendicular (hy : y ∈ C.W) (hz : z ∈ C.D) :
    (Q C y z)ᵀ * A C y * jacobian (fun r ↦ v C (y, r)) z = 0 := by
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro Z
  obtain ⟨h₁,h₂⟩ := vertical_derivatives C hy hz Z
  have hv := (v_derivatives C hy hz 0 Z).2.1
  rw [rectangular_action,jacobian,LinearEquiv.apply_symm_apply,ContinuousLinearMap.coe_coe,
    hv,Q_transpose,h₁,← hv,h₂,neg_smul,add_neg_cancel,map_zero,LinearMap.zero_apply]

#print axioms v_derivatives
#print axioms perpendicular

end DefinableGradient.NormalChart.DiskMetric
