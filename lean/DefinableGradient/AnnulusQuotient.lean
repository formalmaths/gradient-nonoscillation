module

public import DefinableGradient.AnnulusHeight
public import DefinableGradient.QuadraticFieldSplit

/-! # The quotient rule in base and scalar coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Annulus
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open InnerProductSpace
variable {m : ℕ} {a : Point m → ℝ} {b : Point m} {v : ℝ}

/-- Lemma 4.9 (lem:annulus-transfer, eq:annulus-gradient).
The two projections on the point with the given scalar coordinate. -/
theorem projections (b : Point m) (s : ℝ) :
    base (pair b s) = b ∧ Lift.last (pair b s) = s :=
  ⟨fstCoord_concat _ _,congrArg (fun w : Point 1 ↦ w 0) (last_concat b (singletonCoord s))⟩

/-- Lemma 4.9 (lem:annulus-transfer, eq:annulus-gradient). Compute
a(b)Du(b,va(b)) by the quotient rule, including the unit last column. -/
theorem quotient_row (ha : 0 < a b) (hd : DifferentiableAt ℝ a b) (v : ℝ) :
    a b • fderiv ℝ (quotient a) (pair b (v * a b)) =
      toDual ℝ _ (pair ((-v) • gradient a b) 1) := by
  let y := pair b (v * a b)
  let L : Point (m + 1) →L[ℝ] Point m :=
    (ContinuousLinearMap.fst ℝ _ _).comp (unpack m 1).toContinuousLinearMap
  let R : Point (m + 1) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last m)
  have hl (c : Point m) (s : ℝ) : L (pair c s) = c := (projections c s).1
  have hr (c : Point m) (s : ℝ) : R (pair c s) = s := (projections c s).2
  have hly : L y = b := hl _ _
  have hry : R y = v * a b := hr _ _
  have h₁ : HasFDerivAt (a ∘ L) ((fderiv ℝ a b).comp L) y := by
    have hh := hd.hasFDerivAt
    rw [← hly] at hh
    rw [← hly]
    exact hh.comp y L.hasFDerivAt
  have hp : (a ∘ L) y ≠ 0 := by rw [Function.comp_apply,hly]; exact ha.ne'
  have h₂ := (hasDerivAt_inv hp).comp_hasFDerivAt y h₁
  have h := h₂.mul R.hasFDerivAt
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨⟨c,s⟩,rfl⟩ := (splitHomeo m).surjective w
  change a b * (fderiv ℝ (quotient a) y (pair c s)) =
    ⟪concatenate ((-v) • gradient a b) (singletonCoord 1),concatenate c (singletonCoord s)⟫
  have he : ⟪singletonCoord 1,singletonCoord s⟫ = s := by
    change ⟪Barrier.scalarIsometry 1,Barrier.scalarIsometry s⟫ = s
    rw [Barrier.scalarIsometry.inner_map_map]
    simp
  rw [Barrier.inner_concat,he,real_inner_smul_left,inner_gradient_left]
  refine congrArg (fun f : Point (m + 1) →L[ℝ] ℝ ↦ a b * f (pair c s)) h.fderiv |>.trans ?_
  simp only [Function.comp_apply,add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,smul_eq_mul,hl,hr,hly,hry]
  field_simp
  ring

/-- Lemma 4.9 (lem:annulus-transfer, eq:annulus-gradient).
The exact squared norm is the sum over the two orthogonal blocks. -/
theorem quotient_norm (ha : 0 < a b) (hd : DifferentiableAt ℝ a b) (v : ℝ) :
    a b * ‖fderiv ℝ (quotient a) (pair b (v * a b))‖ =
      Real.sqrt (1 + v^2 * ‖fderiv ℝ a b‖^2) := by
  have h := congrArg norm (quotient_row ha hd v)
  rw [norm_smul,Real.norm_of_nonneg ha.le,LinearIsometryEquiv.norm_map] at h
  rw [h,← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  have he : ‖singletonCoord 1‖ = 1 := by
    change ‖Barrier.scalarIsometry 1‖ = 1
    rw [Barrier.scalarIsometry.norm_map,norm_one]
  have hg : ‖gradient a b‖ = ‖fderiv ℝ a b‖ := by
    rw [← (toDual ℝ (Point m)).norm_map,toDual_gradient]
  rw [pair,Fourth.norm_cat,he,norm_smul,norm_neg,Real.norm_eq_abs,hg,mul_pow,sq_abs]
  ring

#print axioms projections
#print axioms quotient_row
#print axioms quotient_norm

end DefinableGradient.Lift.Annulus
