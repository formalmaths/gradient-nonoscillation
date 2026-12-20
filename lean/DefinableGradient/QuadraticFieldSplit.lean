module

public import DefinableGradient.QuadraticRadius
public import DefinableGradient.GradientDef
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The horizontal and vertical derivatives in the quadratic estimate -/

@[expose] public section
noncomputable section
open Set Filter Topology Matrix
open scoped RealInnerProductSpace
namespace DefinableGradient.Barrier
open Formula OMinimal NormalChart InnerProductSpace
variable {m k : ℕ} {G : Point (m + k) → ℝ}

/-- Lemma 2.55 (nri:s2:quadratic), the norm of the base derivative. -/
def baseNorm (G : Point (m + k) → ℝ) (z : Point (m + k)) : ℝ :=
  ‖fderiv ℝ (fun b ↦ G (concatenate b (last m k z))) (fstCoord m k z)‖

/-- Lemma 2.55 (nri:s2:quadratic), the vertical gradient. -/
def vertGrad (G : Point (m + k) → ℝ) (z : Point (m + k)) : Point k :=
  gradient (fun y ↦ G (concatenate (fstCoord m k z) y)) (last m k z)

theorem baseNorm_cat (b : Point m) (y : Point k) : baseNorm G (concatenate b y) =
    ‖fderiv ℝ (fun z ↦ G (concatenate z y)) b‖ := by
  simp only [baseNorm,fstCoord_concat,last_concat]

theorem vertGrad_cat (b : Point m) (y : Point k) : vertGrad G (concatenate b y) =
    gradient (fun v ↦ G (concatenate b v)) y := by
  simp only [vertGrad,fstCoord_concat,last_concat]

/-- The Euclidean inner product splits over the two blocks of coordinates. -/
theorem inner_concat (a b : Point m) (x y : Point k) :
    ⟪concatenate a x,concatenate b y⟫ = ⟪a,b⟫ + ⟪x,y⟫ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_add,
    concatenate,Fin.append_left,Fin.append_right]

/-- Lemma 2.55 (nri:s2:quadratic), the two partial gradients are the
corresponding coordinate blocks of the full Euclidean gradient. -/
theorem grad_split {b : Point m} {y : Point k} (h : DifferentiableAt ℝ G (concatenate b y)) :
    gradient (fun z ↦ G (concatenate z y)) b = fstCoord m k (gradient G (concatenate b y)) ∧
    gradient (fun v ↦ G (concatenate b v)) y = last m k (gradient G (concatenate b y)) := by
  let L := (unpack m k).symm.toContinuousLinearMap
  have hl := h.hasFDerivAt.comp b (L.hasFDerivAt.comp b
    ((hasFDerivAt_id b).prodMk (hasFDerivAt_const y b)))
  have hr := h.hasFDerivAt.comp y (L.hasFDerivAt.comp y
    ((hasFDerivAt_const b y).prodMk (hasFDerivAt_id y)))
  let v := gradient G (concatenate b y)
  constructor
  · apply ext_inner_right ℝ
    intro e
    rw [inner_gradient_left]
    calc
      _ = fderiv ℝ G (concatenate b y) (concatenate e (0 : Point k)) :=
        congrArg (fun T : Point m →L[ℝ] ℝ ↦ T e) hl.fderiv
      _ = ⟪v,concatenate e (0 : Point k)⟫ := inner_gradient_left.symm
      _ = _ := by
        nth_rw 1 [← split_coords v]
        rw [inner_concat,inner_zero_right,add_zero]
  · apply ext_inner_right ℝ
    intro e
    rw [inner_gradient_left]
    calc
      _ = fderiv ℝ G (concatenate b y) (concatenate (0 : Point m) e) :=
        congrArg (fun T : Point k →L[ℝ] ℝ ↦ T e) hr.fderiv
      _ = ⟪v,concatenate (0 : Point m) e⟫ := inner_gradient_left.symm
      _ = _ := by
        nth_rw 1 [← split_coords v]
        rw [inner_concat,inner_zero_right,zero_add]

/-- Lemma 2.55 (nri:s2:quadratic), H and p read from the full gradient. -/
theorem fields_eq {z : Point (m + k)} (h : DifferentiableAt ℝ G z) :
    baseNorm G z = ‖fstCoord m k (gradient G z)‖ ∧
    vertGrad G z = last m k (gradient G z) := by
  obtain ⟨⟨b,y⟩,rfl⟩ := (unpack m k).symm.surjective z
  change DifferentiableAt ℝ G (concatenate b y) at h
  obtain ⟨hb,hy⟩ := grad_split h
  change baseNorm G (concatenate b y) = _ ∧ vertGrad G (concatenate b y) = _
  rw [baseNorm_cat,vertGrad_cat,← toDual_gradient,LinearIsometryEquiv.norm_map,hb,hy]
  exact ⟨rfl,rfl⟩

#print axioms baseNorm_cat
#print axioms vertGrad_cat
#print axioms inner_concat
#print axioms grad_split
#print axioms fields_eq
end DefinableGradient.Barrier
