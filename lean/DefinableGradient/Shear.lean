module

public import DefinableGradient.Definitions
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Shears and planar rotations

Setting 9.2 and Lemma 9.3 of the definable gradient preprint.
-/

@[expose] public section
noncomputable section
open Matrix WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Shear

local notation "act₂" => toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
local notation "act₃" => toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)

/-- Setting 9.2 (`set:shear`). The planar quarter turn. -/
def J : Mat 2 := !![0, -1; 1, 0]

/-- Setting 9.2 (`set:shear`). Parametrization of the unit circle. -/
def E (s : ℝ) : Point 2 := toLp 2 ![Real.cos s, Real.sin s]

/-- Setting 9.2 (`set:shear`), equation (9.7). -/
def B (u : Point 2) : Mat 3 :=
  !![1 + ‖u‖^2, -u 0, -u 1; -u 0, 1, 0; -u 1, 0, 1]

/-- Setting 9.2 (`set:shear`), equation (9.7). -/
def H (u : Point 2) : Point 2 := (2 * (1 + ‖u‖^2)⁻¹) • act₂ J u

/-- Lemma 9.3 (`lem:shear`). Triangular shear matrix. -/
def S (u : Point 2) : Mat 3 := !![1, 0, 0; -u 0, 1, 0; -u 1, 0, 1]

/-- Lemma 9.3 (`lem:shear`), right hand side of equation (9.8). -/
def inverseMatrix (u : Point 2) : Mat 3 :=
  !![1, u 0, u 1; u 0, 1 + (u 0)^2, u 0 * u 1; u 1, u 1 * u 0, 1 + (u 1)^2]

/-- Coordinate form of the squared norm used in Lemma 9.3. -/
theorem sq2 (u : Point 2) : ‖u‖^2 = (u 0)^2 + (u 1)^2 := by
  rw [vector_norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]

/-- Coordinate form of the squared norm used in Lemma 9.3. -/
theorem sq3 (w : Point 3) : ‖w‖^2 = (w 0)^2 + (w 1)^2 + (w 2)^2 := by
  rw [vector_norm_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]

/-- Lemma 9.3(i) (`lem:shear`), factorization and the inverse shear. -/
theorem shear_factor (u : Point 2) :
    B u = (S u)ᴴ * S u ∧ S (-u) * S u = 1 ∧
    inverseMatrix u = S (-u) * (S (-u))ᴴ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [B, S, inverseMatrix, sq2, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

/-- Lemma 9.3(i) (`lem:shear`), equations (9.8) and (9.9). -/
theorem shear_inverse (u : Point 2) :
    B u = (B u)ᵀ ∧ (B u).PosDef ∧ (B u)⁻¹ = inverseMatrix u := by
  obtain ⟨hb, hs, hi⟩ := shear_factor u
  have hin : Function.Injective (S u).mulVec := by
    intro x y h
    have hh := congrArg (S (-u)).mulVec h
    simpa only [mulVec_mulVec, hs, one_mulVec] using hh
  have hpos : (B u).PosDef := hb.symm ▸ PosDef.conjTranspose_mul_self (S u) hin
  refine ⟨?_, hpos, Matrix.inv_eq_left_inv ?_⟩
  · ext i j
    have h := congrFun (congrFun hpos.isHermitian i) j
    simpa using h.symm
  · have hs' : S u * S (-u) = 1 := mul_eq_one_comm.mp hs
    rw [hi, hb, Matrix.mul_assoc, ← Matrix.mul_assoc (S (-u))ᴴ, ← conjTranspose_mul,
      hs', conjTranspose_one, one_mul, hs]

/-- Lemma 9.3(ii) (`lem:shear`), norm of the shear perturbation. -/
theorem shear_perturbation (u : Point 2) (w : Point 3) :
    ‖act₃ (S u) w - w‖ ≤ ‖u‖ * ‖w‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, sq2, sq3, sq3]
  simp only [PiLp.sub_apply, ofLp_toEuclideanCLM, mulVec, dotProduct, Fin.sum_univ_three, S]
  norm_num
  nlinarith [mul_nonneg (add_nonneg (sq_nonneg (u 0)) (sq_nonneg (u 1)))
    (add_nonneg (sq_nonneg (w 1)) (sq_nonneg (w 2)))]


/-- Lemma 9.3(ii) (`lem:shear`). Triangle inequality for the shear. -/
theorem shear_upper (u : Point 2) (w : Point 3) :
    ‖act₃ (S u) w‖ ≤ (1 + ‖u‖) * ‖w‖ := by
  calc
    _ ≤ ‖act₃ (S u) w - w‖ + ‖w‖ := norm_le_norm_sub_add _ _
    _ ≤ ‖u‖ * ‖w‖ + ‖w‖ := by gcongr; exact shear_perturbation u w
    _ = _ := by ring

/-- Lemma 9.3(ii) (`lem:shear`), via the bounds for the shear and its inverse. -/
theorem shear_ellipticity (u : Point 2) (w : Point 3) :
    (1 + ‖u‖)⁻¹ ^ 2 * ‖w‖^2 ≤ ⟪w,act₃ (B u) w⟫ ∧
    ⟪w,act₃ (B u) w⟫ ≤ (1 + ‖u‖)^2 * ‖w‖^2 := by
  have he : ⟪w,act₃ (B u) w⟫ = ‖act₃ (S u) w‖^2 := by
    rw [sq3, PiLp.inner_apply]
    simp [B, S, sq2, mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have hcut : act₃ (S (-u)) (act₃ (S u) w) = w := by
    change (act₃ (S (-u)) * act₃ (S u)) w = w
    rw [← map_mul, (shear_factor u).2.1, map_one]
    rfl
  have hlo : (1 + ‖u‖)⁻¹ * ‖w‖ ≤ ‖act₃ (S u) w‖ := by
    rw [inv_mul_le_iff₀ (by positivity)]
    simpa only [hcut, norm_neg] using shear_upper (-u) (act₃ (S u) w)
  rw [he, ← mul_pow, ← mul_pow]
  exact ⟨(sq_le_sq₀ (by positivity) (by positivity)).mpr hlo,
    (sq_le_sq₀ (by positivity) (by positivity)).mpr (shear_upper u w)⟩

/-- Lemma 9.3(iii) (`lem:shear`), the off-diagonal part of the difference. -/
def off (u : Point 2) : Mat 3 := !![0, -u 0, -u 1; -u 0, 0, 0; -u 1, 0, 0]

/-- Lemma 9.3(iii) (`lem:shear`). The squared Cauchy–Schwarz remainder in
dimension two is the square of a determinant. -/
theorem off_norm (u : Point 2) : ‖off u‖ ≤ ‖u‖ := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, sq2, sq3, sq3]
  simp only [ofLp_toEuclideanCLM, mulVec, dotProduct, Fin.sum_univ_three, off]
  norm_num
  nlinarith [sq_nonneg (u 0 * w 2 - u 1 * w 1)]

/-- Lemma 9.3(iii) (`lem:shear`), testing on (1,0,0) for the lower bound. -/
theorem difference_lower (u v : Point 2) : ‖u-v‖ ≤ ‖B u - B v‖ := by
  let w : Point 3 := toLp 2 ![1,0,0]
  have hw : ‖w‖ = 1 := by
    rw [vector_norm_eq, Fin.sum_univ_three]
    norm_num [w]
  have ht := (act₃ (B u - B v)).le_opNorm w
  rw [hw, mul_one, ← Matrix.cstar_norm_def] at ht
  refine le_trans ?_ ht
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [sq2, sq3]
  simp only [ofLp_toEuclideanCLM, mulVec, dotProduct, Fin.sum_univ_three,
    PiLp.sub_apply, Matrix.sub_apply, B, w]
  norm_num
  nlinarith [sq_nonneg (‖u‖^2 - ‖v‖^2)]

/-- Lemma 9.3(iii) (`lem:shear`). Separate the diagonal difference and
use the reverse triangle inequality on its scalar coefficient. -/
theorem difference_upper (u v : Point 2) :
    ‖B u - B v‖ ≤ (1 + ‖u‖ + ‖v‖) * ‖u-v‖ := by
  let D : Fin 3 → ℝ := ![‖u‖^2 - ‖v‖^2,0,0]
  have he : B u - B v = Matrix.diagonal D + off (u-v) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, D, off] <;> ring
  have hd : ‖Matrix.diagonal D‖ ≤ (‖u‖ + ‖v‖) * ‖u-v‖ := by
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    fin_cases i
    · change ‖‖u‖^2 - ‖v‖^2‖ ≤ _
      rw [Real.norm_eq_abs, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖u‖ + ‖v‖)]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v) (by positivity)
    · change ‖(0 : ℝ)‖ ≤ _
      rw [norm_zero]
      positivity
    · change ‖(0 : ℝ)‖ ≤ _
      rw [norm_zero]
      positivity
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hd (off_norm (u-v))).trans_eq (by ring))

/-- Lemma 9.3(iv) (`lem:shear`), norm preservation by the planar quarter turn. -/
theorem norm_rotation (v : Point 2) : ‖act₂ J v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [sq2, sq2]
  simp [J, mulVec, dotProduct, Fin.sum_univ_two, add_comm]

/-- Lemma 9.3(iv) (`lem:shear`), equation (9.10) applied to v. -/
theorem profile_derivative (u v : Point 2) :
    fderiv ℝ H u v = (2 * (1 + ‖u‖^2)⁻¹) •
      act₂ J (v - (2 * (1 + ‖u‖^2)⁻¹ * ⟪u,v⟫) • u) := by
  have hd := (hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_add (1 : ℝ)
  have hp : 0 < 1 + ‖u‖^2 := by positivity
  have hi := (hasDerivAt_inv hp.ne').comp_hasFDerivAt u hd
  have h := (hi.const_mul 2).smul (act₂ J).hasFDerivAt
  change fderiv ℝ ((fun x : Point 2 ↦ (2 : ℝ) * (1 + ‖x‖^2)⁻¹) •
    (fun x ↦ act₂ J x)) u v = _
  refine (congrArg (fun l : Point 2 →L[ℝ] Point 2 ↦ l v) h.fderiv).trans ?_
  simp only [Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    coe_innerSL_apply, smul_eq_mul, map_sub, map_smul, ← inv_pow, two_smul]
  module

/-- Lemma 9.3(iv) (`lem:shear`), equation (9.10) in the radial direction. -/
theorem profile_radial (u : Point 2) :
    fderiv ℝ H u u = (1 - 2 * (1 + ‖u‖^2)⁻¹ * ‖u‖^2) • H u := by
  rw [profile_derivative, real_inner_self_eq_norm_sq, map_sub, map_smul, H]
  module

/-- Lemma 9.3(iv) (`lem:shear`). The symmetric factor in (9.10) is a contraction.
Its squared norm deficit is a nonnegative square. -/
theorem radial_contraction (u v : Point 2) :
    ‖v - (2 * (1 + ‖u‖^2)⁻¹ * ⟪u,v⟫) • u‖ ≤ ‖v‖ := by
  have hd : 0 < 1 + ‖u‖^2 := by positivity
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm v u, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]
  calc
    _ = ‖v‖^2 - (2 * (1 + ‖u‖^2)⁻¹ * ⟪v,u⟫)^2 := by field_simp; ring
    _ ≤ _ := sub_le_self _ (sq_nonneg _)

/-- Lemma 9.3(iv) (`lem:shear`). All three bounds for the transverse profile. -/
theorem profile_bounds (u : Point 2) :
    ‖H u‖ ≤ 1 ∧ ‖fderiv ℝ H u‖ ≤ 2 ∧ ‖fderiv ℝ H u u‖ ≤ 1 := by
  have hd : 0 < 1 + ‖u‖^2 := by positivity
  have hn : ‖H u‖ ≤ 1 := by
    rw [H, norm_smul, norm_rotation, Real.norm_of_nonneg (by positivity),
      mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ hd]
    nlinarith [sq_nonneg (‖u‖ - 1)]
  refine ⟨hn, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [profile_derivative, norm_smul, norm_rotation, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_of_le_one_right (by norm_num)
      (inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖u‖]))) (radial_contraction u v)
      (norm_nonneg _) (by norm_num)
  · rw [profile_radial, norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hn
    rw [abs_le, mul_right_comm (2 : ℝ), ← div_eq_mul_inv]
    constructor
    · apply le_sub_iff_add_le.mpr
      rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hd]
      linarith
    · exact sub_le_self _ (by positivity)

/-- Setting 9.2 (`set:shear`) with all data as parameters and their defining equations. -/
structure ShearData (j : Mat 2) (e : ℝ → Point 2) (b : Point 2 → Mat 3)
    (h : Point 2 → Point 2) : Prop where
  rotation : j = J
  circle : ∀ s, e s = E s
  metric : ∀ x, b x = B x
  profile : ∀ x, h x = (2 * (1 + ‖x‖^2)⁻¹) • act₂ j x

/-- Lemma 9.3 (`lem:shear`), all four parts with the data of Setting 9.2. -/
theorem shear (j : Mat 2) (e : ℝ → Point 2) (b : Point 2 → Mat 3) (h : Point 2 → Point 2)
    (hdata : ShearData j e b h) (u : Point 2) :
    (b u = (b u)ᵀ ∧ (b u).PosDef ∧ (b u)⁻¹ = inverseMatrix u) ∧
    (∀ w : Point 3, (1 + ‖u‖)⁻¹ ^ 2 * ‖w‖^2 ≤ ⟪w,act₃ (b u) w⟫ ∧
      ⟪w,act₃ (b u) w⟫ ≤ (1 + ‖u‖)^2 * ‖w‖^2) ∧
    (∀ v : Point 2, ‖u-v‖ ≤ ‖b u - b v‖ ∧
      ‖b u - b v‖ ≤ (1 + ‖u‖ + ‖v‖) * ‖u-v‖) ∧
    (‖h u‖ ≤ 1 ∧ ‖fderiv ℝ h u‖ ≤ 2 ∧ ‖fderiv ℝ h u u‖ ≤ 1) := by
  obtain ⟨rfl, _, hb, hh⟩ := hdata
  have hb' : b = B := funext hb
  have hh' : h = H := funext hh
  rw [hb', hh']
  exact ⟨shear_inverse u, shear_ellipticity u,
    fun v ↦ ⟨difference_lower u v, difference_upper u v⟩, profile_bounds u⟩

#print axioms J
#print axioms E
#print axioms B
#print axioms H
#print axioms S
#print axioms inverseMatrix
#print axioms sq2
#print axioms sq3
#print axioms shear_factor
#print axioms shear_inverse
#print axioms shear_perturbation
#print axioms shear_upper
#print axioms shear_ellipticity
#print axioms off
#print axioms off_norm
#print axioms difference_lower
#print axioms difference_upper
#print axioms norm_rotation
#print axioms profile_derivative
#print axioms profile_radial
#print axioms radial_contraction
#print axioms profile_bounds
#print axioms ShearData
#print axioms shear

end DefinableGradient.Shear
