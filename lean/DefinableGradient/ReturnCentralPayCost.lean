module

public import DefinableGradient.ReturnLegs
public import DefinableGradient.DiskMetricSR
public import DefinableGradient.DiskMetricConcat
public import DefinableGradient.LevelChoiceCoordinates
public import DefinableGradient.QuadraticSecondSelection

/-! # Solving in the lifted variables and estimating the component costs -/

@[expose] public section
noncomputable section
open Set
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Central
open Matrix NormalChart

variable {m k l p : ℕ} {a R μ γ κ K τ α ν lam π : ℝ} {A : Point k} {q de dH dχ X c : Point m}
  {G : Mat m} {L : Mat (m + 1)} {W : Point (m + 1)}
  {dζ : Point m × ℝ →L[ℝ] Point m × ℝ} {dψ : Point m →L[ℝ] Point l}
  {dj : Point m →L[ℝ] Point p} {dσ : Point m →L[ℝ] Point k}

/-- Lemma 6.4 (nri:central, eq:central-amplified). Invert the nonsingular
joint derivative and decode the prescribed negative field into its two
coordinate blocks. -/
theorem solve (hd : LinearMap.det dζ.toLinearMap ≠ 0) (W : Point (m + 1)) :
    ∃ c t, Cap.pair (dζ (c,t)) = -W := by
  have hu := isUnit_iff_ne_zero.mpr hd
  obtain ⟨⟨c,t⟩,h⟩ := (LinearMap.equivOfIsUnitDet hu).surjective (Levels.Choice.readPair (-W))
  rw [LinearMap.equivOfIsUnitDet_apply] at h
  exact ⟨c,t,(congrArg Cap.pair h).trans (Levels.Choice.pair_read _)⟩

/-- Lemma 6.4 (nri:central, eq:central-scaled). Project the derivative
of Υ onto each coordinate block. The scalar gradient has the norm of its
Fréchet derivative. -/
theorem scaled {σ : Point m → Point k} {χ : Point m → ℝ} {y : Point m}
    (ha : 0 < a) (hσ : DifferentiableAt ℝ σ y) (hχ : DifferentiableAt ℝ χ y)
    (hy : a * ‖fderiv ℝ (fun x ↦ concatenate (σ x) (singletonCoord (χ x))) y‖ ≤ ν) :
    a * max ‖fderiv ℝ σ y‖ ‖gradient χ y‖ ≤ ν := by
  let g := Barrier.scalarIsometry ∘ χ
  have hg := Barrier.scalarIsometry.toContinuousLinearMap.hasFDerivAt.comp y hχ.hasFDerivAt
  let Y := fun x ↦ concatenate (σ x) (g x)
  have h (w : Point m) := DiskMetric.concat_derivative hσ hg.differentiableAt w
  apply le_trans _ hy
  apply mul_le_mul_of_nonneg_left _ ha.le
  rw [gradient,LinearIsometryEquiv.norm_map]
  refine max_le (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_)
  · exact fun w ↦ (h w).1.trans ((fderiv ℝ Y y).le_opNorm w)
  · intro w
    have ht := (h w).2
    rw [hg.fderiv] at ht
    rw [← Barrier.scalarIsometry.norm_map (fderiv ℝ χ y w)]
    exact ht.trans ((fderiv ℝ Y y).le_opNorm w)

/-- Lemma 6.4 (nri:central, eq:central-cost). Both squared terms of the
reserve are nonnegative. Bound them separately, using X = −G⁻¹q. -/
theorem cost (ha : 0 < a) (hμ : 0 < μ)
    (hreserve : μ ^ 2 = ‖A‖ ^ 2 + a ^ 2 * ‖dj (toEuclideanLin G⁻¹ q)‖ ^ 2)
    (hsmall : max (a * μ) |π| ≤ γ * lam) :
    max (max (a * ‖A‖) (a ^ 2 * ‖dj (-toEuclideanLin G⁻¹ q)‖)) |π| ≤ γ * lam := by
  obtain ⟨hm,hπ⟩ := max_le_iff.mp hsmall
  have hA : ‖A‖ ≤ μ := by
    apply le_of_sq_le_sq _ hμ.le
    exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq hreserve.symm
  have hj : a * ‖dj (toEuclideanLin G⁻¹ q)‖ ≤ μ := by
    apply le_of_sq_le_sq _ hμ.le
    rw [mul_pow,hreserve]
    exact le_add_of_nonneg_left (sq_nonneg _)
  refine max_le (max_le ((mul_le_mul_of_nonneg_left hA ha.le).trans hm) ?_) hπ
  rw [map_neg,norm_neg,sq,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hj ha.le).trans hm

#print axioms solve
#print axioms scaled
#print axioms cost

end DefinableGradient.Return.Central
