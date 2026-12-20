module

public import DefinableGradient.ComparisonTests

/-! # The coordinate correction and its pairing with arbitrary vectors -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace Sample
variable (C : DataLift) {b c w : Point C.m} {y z v : Point (C.m + 1)}
    {G : Set (Point C.m)} {Λ : ℝ}
    {E : Point C.m → Mat (C.m + 1)} {L : Point (C.m + 1) → Mat (C.m + 1)}
    {j : Fin (C.m + 1)}

/-- Lemma 4.12 (nri:rows, eq:lift-christoffel). The coordinate definition
of Γ gives precisely the displayed identity for every test vector. -/
theorem christoffel (hb : b ∈ C.U) (w c ξ : Point C.m) :
    let d := fderiv ℝ C.g b
    2 * ⟪ξ,toEuclideanLin (C.g b) (correction C.g b w c)⟫ =
      ⟪ξ,toEuclideanLin (d w) c⟫ + ⟪ξ,toEuclideanLin (d c) w⟫ -
        ⟪w,toEuclideanLin (d ξ) c⟫ := by
  intro d
  let q := (innerSL ℝ w).comp ((chartAction.comp d).flip c)
  let u := (toDual ℝ _).symm q
  have h : correction C.g b w c = toEuclideanLin (C.g b)⁻¹
      ((2 : ℝ)⁻¹ • (toEuclideanLin (d w) c + toEuclideanLin (d c) w - u)) := by
    unfold correction
    dsimp only
    congr 1
    ext i
    have he : u i = ⟪w,toEuclideanLin (d (EuclideanSpace.single i 1)) c⟫ := by
      unfold u
      rw [Rows.coordinates,EuclideanSpace.basisFun_apply]
      rfl
    change (toEuclideanLin (d w) c i + toEuclideanLin (d c) w i -
      ⟪w,toEuclideanLin (d (EuclideanSpace.single i 1)) c⟫) / 2 =
      (2 : ℝ)⁻¹ * (toEuclideanLin (d w) c i + toEuclideanLin (d c) w i - u i)
    rw [he]
    ring
  have hu : ⟪ξ,u⟫ = ⟪w,toEuclideanLin (d ξ) c⟫ := by
    unfold u
    rw [real_inner_comm,toDual_symm_apply]
    rfl
  have hd := isUnit_iff_ne_zero.mpr (Bands.graph_metric_pos C.toNormal hb).det_pos.ne'
  rw [h,← Rotation.act_mul,mul_nonsing_inv _ hd,Rotation.act_one,real_inner_smul_right,
    inner_sub_right,inner_add_right,hu]
  ring

/-- Lemma 4.12 (nri:rows, eq:lift-koszul). The metric is differentiable on U
by its local matrix product representation. -/
theorem regular_metric (hb : b ∈ C.U) : DifferentiableAt ℝ C.g b := by
  let d := (dim C.m C.k).val
  let J : (Point C.m →L[ℝ] Point d) →L[ℝ] Matrix (Fin d) (Fin C.m) ℝ :=
    (toEuclideanLin.trans LinearMap.toContinuousLinearMap).symm.toLinearMap.toContinuousLinearMap
  have hP := (Barrier.NoReturn.position C.toNormal).1
  have hj : ContDiffOn ℝ (1 : ℕ) (jacobian C.P) C.U :=
    J.contDiff.comp_contDiffOn (hP.fderiv_of_isOpen C.base.1 (by norm_num))
  have hM : ContDiffOn ℝ (1 : ℕ) (C.M ∘ C.P) C.U := C.smoothM.of_le (by norm_num)
  have hg := FrameCalc.smooth_mul (FrameCalc.smooth_mul
    (FrameCalc.smooth_transpose (j := 1) hj) hM) hj
  have hc : ContDiffOn ℝ (1 : ℕ) C.g C.U := hg.congr C.metric
  exact (hc.contDiffAt (C.base.1.mem_nhds hb)).differentiableAt (by norm_num)

#print axioms christoffel
#print axioms regular_metric

end DefinableGradient.Lift.Comparison
