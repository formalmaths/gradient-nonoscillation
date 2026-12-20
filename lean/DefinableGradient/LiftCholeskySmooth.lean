module

public import DefinableGradient.LiftCholeskyDef

/-! # Smoothness of the triangular factor on the nonsingular locus -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Cholesky
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace FrameCalc
variable {m p : ℕ} {A B : Mat p} {S : OMinimal} {U : Set (Point m)}
    {Y : Point m → Mat p}

/-- Lemma 4.11 (nri:pk:lift, eq:lift-factor). Each column is the
image of the matrix by a fixed continuous linear map. -/
theorem smooth_column (hc : ContDiffOn ℝ 1 Y U) (i : Fin p) :
    ContDiffOn ℝ 1 (fun b ↦ columns (Y b) i) U := by
  let L : Mat p →L[ℝ] Point p := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ columns A i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact L.contDiff.comp_contDiffOn hc

/-- Lemma 4.11 (nri:pk:lift, eq:lift-factor). Smoothness of each
orthogonal residual follows by induction over the preceding columns. -/
theorem smooth_residual (hc : ContDiffOn ℝ 1 Y U) (hu : ∀ b ∈ U, (Y b).det ≠ 0) (i : Fin p) :
    ContDiffOn ℝ 1 (fun b ↦ gramSchmidt ℝ (columns (Y b)) i) U := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let g := fun (j : Fin p) b ↦ gramSchmidt ℝ (columns (Y b)) j
    have he (b) : gramSchmidt ℝ (columns (Y b)) i =
        columns (Y b) i - ∑ j ∈ Finset.Iio i,
          (⟪g j b,columns (Y b) i⟫ / ‖g j b‖^2) • g j b := by
      have h := gramSchmidt_def'' ℝ (columns (Y b)) i
      simp only [RCLike.ofReal_real_eq_id,id_eq] at h
      exact (eq_sub_iff_add_eq.mpr h.symm)
    simp_rw [he]
    refine (smooth_column hc i).sub (ContDiffOn.sum ?_)
    intro j hj
    have hg := ih j (Finset.mem_Iio.mp hj)
    exact ((hg.inner ℝ (smooth_column hc i)).div (hg.norm_sq (𝕜 := ℝ))
      (fun b hb ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr
        (gramSchmidt_ne_zero j (independent (hu b hb)))))).smul hg

/-- Lemma 4.11 (nri:pk:lift, eq:lift-factor). Normalize the nonzero
residuals and take their inner products with the columns. This works on
the same domain as Y and requires no further restriction. -/
theorem smooth_factor (hc : ContDiffOn ℝ 1 Y U) (hu : ∀ b ∈ U, (Y b).det ≠ 0) :
    ContDiffOn ℝ 1 (factor ∘ Y) U := by
  have hg (i) : ContDiffOn ℝ 1 (fun b ↦ gramSchmidtNormed ℝ (columns (Y b)) i) U := by
    have h := smooth_residual hc hu i
    have hn (b) (hb : b ∈ U) := gramSchmidt_ne_zero i (independent (hu b hb))
    exact ((h.norm ℝ hn).inv (fun b hb ↦ norm_ne_zero_iff.mpr (hn b hb))).smul h
  have hf : ContDiffOn ℝ 1 (flatten ∘ factor ∘ Y) U := by
    apply contDiffOn_euclidean.mpr
    intro l
    let j := finProdFinEquiv.symm l
    exact (hg j.1).inner ℝ (smooth_column hc j.2)
  rw [← FrameSmooth.unpack_matrix (factor ∘ Y)]
  exact (FrameSmooth.readMatrix p p).contDiff.comp_contDiffOn hf

#print axioms smooth_column
#print axioms smooth_residual
#print axioms smooth_factor

end DefinableGradient.Lift.Cholesky
