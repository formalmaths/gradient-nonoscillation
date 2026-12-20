module

public import DefinableGradient.Shear
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Lemma 9.3 (lem:shear), the determinant and the two perturbation norms -/

@[expose] public section
noncomputable section
open Matrix WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Shear

local notation "act₂" => toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
local notation "act₃" => toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)

/-- Lemma 9.3(i) (lem:shear). The shear on an
arbitrary scalar and a planar vector. -/
theorem shear_action (u : Point 2) (a : ℝ) (b : Point 2) :
    S u *ᵥ ![a,b 0,b 1] = ![a,(b - a • u) 0,(b - a • u) 1] := by
  funext i
  fin_cases i <;> simp [S,mulVec,dotProduct,Fin.sum_univ_three] <;> ring

#print axioms shear_action

/-- Lemma 9.3(i) (lem:shear), before eq:shear-factor. Calculate the
determinant first. It makes the Gram factorization positive definite. -/
theorem shear_gram (u : Point 2) :
    (S u).det = 1 ∧ B u = (S u)ᵀ * S u ∧ B u = (B u)ᵀ ∧ (B u).PosDef := by
  have hd : (S u).det = 1 := by simp [S,det_fin_three]
  have hin : Function.Injective (S u).mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (hd.symm ▸ isUnit_one))
  have hb := (shear_factor u).1
  have hp : (B u).PosDef := hb.symm ▸ PosDef.conjTranspose_mul_self (S u) hin
  rw [conjTranspose_eq_transpose_of_trivial] at hb
  refine ⟨hd,hb,?_,hp⟩
  rw [hb,transpose_mul,transpose_transpose]

#print axioms shear_gram

/-- Lemma 9.3(i) (lem:shear), eq:shear-factor and nri:shear.
Apply S to (a,b + au) and take the inverse of SᵀS in reverse order. -/
theorem inverse_factor (u : Point 2) :
    (S u)⁻¹ = S (-u) ∧ (B u)⁻¹ = (S u)⁻¹ * ((S u)⁻¹)ᵀ ∧
    (S u)⁻¹ * ((S u)⁻¹)ᵀ = inverseMatrix u := by
  have hi : (S u)⁻¹ = S (-u) := by
    apply Matrix.inv_eq_right_inv
    apply ext_iff_mulVec.mpr
    intro v
    let a := v 0
    let b : Point 2 := toLp 2 ![v 1, v 2]
    have hv : v = ![a,b 0,b 1] := by funext i; fin_cases i <;> rfl
    rw [one_mulVec,← mulVec_mulVec,hv,shear_action (-u),smul_neg,sub_neg_eq_add,
      shear_action,add_sub_cancel_right]
  refine ⟨hi,?_,?_⟩
  · rw [(shear_gram u).2.1,Matrix.mul_inv_rev,transpose_nonsing_inv]
  · rw [hi,(shear_factor u).2.2,conjTranspose_eq_transpose_of_trivial]

#print axioms inverse_factor

/-- Lemma 9.3(ii) (lem:shear), after eq:shear-factor. The perturbation
only uses the first coordinate. The first coordinate unit vector
attains the upper bound, including when u is zero. -/
theorem perturbation_norm (u : Point 2) :
    ‖S u - 1‖ = ‖u‖ := by
  let e : Point 3 := toLp 2 ![1,0,0]
  have hnorm : ‖e‖ = 1 := by
    rw [vector_norm_eq,Fin.sum_univ_three]
    norm_num [e]
  have he : ‖act₃ (S u - 1) e‖ = ‖u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [sq3,sq2]
    simp [S,e]
  rw [Matrix.cstar_norm_def]
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro w
    rw [map_sub,map_one]
    exact shear_perturbation u w
  · have h := (act₃ (S u - 1)).le_opNorm e
    rwa [he,hnorm,mul_one] at h

#print axioms perturbation_norm

/-- Lemma 9.3(ii) (lem:shear). Both exact perturbation norms. -/
theorem perturbation_norms (u : Point 2) :
    ‖S u - 1‖ = ‖u‖ ∧ ‖(S u)⁻¹ - 1‖ = ‖u‖ := by
  rw [(inverse_factor u).1,perturbation_norm,perturbation_norm,norm_neg]
  exact ⟨rfl,rfl⟩

#print axioms perturbation_norms


/-- Lemma 9.3(ii) (lem:shear), the quadratic form identity and both
ellipticity estimates. The triangle inequality bounds the norms of
S and its inverse by the same quantity. -/
theorem shear_ellipticity_original (u : Point 2) (w : Point 3) :
    (1 + ‖u‖)⁻¹ ^ 2 * ‖w‖ ^ 2 ≤ ‖act₃ (S u) w‖ ^ 2 ∧
    ‖act₃ (S u) w‖ ^ 2 = ⟪w, act₃ (B u) w⟫ ∧
    ⟪w, act₃ (B u) w⟫ ≤ (1 + ‖u‖) ^ 2 * ‖w‖ ^ 2 := by
  obtain ⟨hdet,hgram,_⟩ := shear_gram u
  obtain ⟨hs,hi⟩ := perturbation_norms u
  have hb (A : Mat 3) (ha : ‖A - 1‖ = ‖u‖) (v : Point 3) :
      ‖act₃ A v‖ ≤ (1 + ‖u‖) * ‖v‖ := by
    have h : ‖A‖ ≤ 1 + ‖u‖ := by
      simpa only [ha,norm_one,add_comm ‖u‖] using norm_le_norm_sub_add A 1
    exact ((act₃ A).le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have hl : (1 + ‖u‖)⁻¹ * ‖w‖ ≤ ‖act₃ (S u) w‖ := by
    rw [inv_mul_le_iff₀ (by positivity)]
    have hi' := hb (S u)⁻¹ hi (act₃ (S u) w)
    have hd : IsUnit (S u).det := hdet.symm ▸ isUnit_one
    have h : act₃ (S u)⁻¹ (act₃ (S u) w) = w := by
      change (act₃ (S u)⁻¹ * act₃ (S u)) w = w
      rw [← map_mul,nonsing_inv_mul _ hd,map_one]
      rfl
    rwa [h] at hi'
  have he : ‖act₃ (S u) w‖ ^ 2 = ⟪w, act₃ (B u) w⟫ := by
    rw [← real_inner_self_eq_norm_sq,hgram,← conjTranspose_eq_transpose_of_trivial,
      map_mul,← Matrix.star_eq_conjTranspose,map_star]
    exact (ContinuousLinearMap.adjoint_inner_right (act₃ (S u)) w (act₃ (S u) w)).symm
  refine ⟨?_,he,?_⟩
  · rw [← mul_pow]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hl
  · rw [← he,← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hb (S u) hs w)

#print axioms shear_ellipticity_original

end DefinableGradient.Shear
