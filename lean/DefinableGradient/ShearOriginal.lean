module

public import DefinableGradient.ShearOriginalFactor
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Lemma 9.3 (lem:shear), the spectral theorem for the profile differential -/

@[expose] public section
noncomputable section
open Matrix WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Shear

local notation "act₂" => toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
local notation "act₃" => toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)

/-- Lemma 9.3(iv) (lem:shear), eq:shear-differential.
The symmetric factor acting before the rotation. -/
def radialFactor (u : Point 2) : Mat 2 :=
  1 - (2 * (1 + ‖u‖ ^ 2)⁻¹) • Matrix.vecMulVec u.ofLp u.ofLp

#print axioms radialFactor

/-- Lemma 9.3(iv) (lem:shear), eq:shear-differential.
Multiply the rank-one matrix by a vector. -/
theorem radial_action (u v : Point 2) :
    act₂ (radialFactor u) v = v - (2 * (1 + ‖u‖ ^ 2)⁻¹ * ⟪u,v⟫) • u := by
  have hi : dotProduct u.ofLp v.ofLp = ⟪u,v⟫ := by
    rw [PiLp.inner_apply]
    simp only [dotProduct,Real.inner_apply]
  apply PiLp.ext
  intro i
  rw [ofLp_toEuclideanCLM,radialFactor,sub_mulVec,one_mulVec,smul_mulVec,
    vecMulVec_mulVec,hi]
  simp only [Pi.sub_apply,Pi.smul_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  change v i - 2 * (1 + ‖u‖ ^ 2)⁻¹ * (u i * ⟪u,v⟫) = _
  ring

#print axioms radial_action

/-- Lemma 9.3(iv) (lem:shear), eq:shear-differential. Express the
product and chain rule calculations in matrix form, and apply the
differential to the radial direction. -/
theorem shear_differential (u : Point 2) :
    let d := 1 + ‖u‖ ^ 2
    fderiv ℝ H u = (2 * d⁻¹) • act₂ (J * radialFactor u) ∧
    fderiv ℝ H u u = (1 - 2 * d⁻¹ * ‖u‖ ^ 2) • H u := by
  intro d
  refine ⟨?_,profile_radial u⟩
  apply ContinuousLinearMap.ext
  intro v
  rw [profile_derivative,map_mul,← radial_action]
  rfl

#print axioms shear_differential

/-- Lemma 9.3(iv) (lem:shear).
In an orthonormal eigenbasis, a vector orthogonal to u has eigenvalue
one. In the remaining case, taking the inner product with u gives
the radial eigenvalue. No division by the norm of u is needed. -/
theorem radial_eigenvalue (u : Point 2) (hA : (radialFactor u).IsHermitian) (i : Fin 2) :
    hA.eigenvalues i = 1 ∨
      hA.eigenvalues i = 1 - 2 * (1 + ‖u‖ ^ 2)⁻¹ * ‖u‖ ^ 2 := by
  let v := hA.eigenvectorBasis i
  let μ := hA.eigenvalues i
  have h : act₂ (radialFactor u) v = μ • v :=
    congrArg (WithLp.toLp 2) (hA.mulVec_eigenvectorBasis i)
  rw [radial_action] at h
  by_cases hv : ⟪u,v⟫ = 0
  · left
    have hn : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    have he := congrArg (fun x ↦ ⟪v,x⟫) h
    rw [hv,mul_zero,zero_smul,sub_zero,real_inner_smul_right,real_inner_self_eq_norm_sq,
      hn,one_pow,mul_one] at he
    exact he.symm
  · right
    have he := congrArg (fun x ↦ ⟪u,x⟫) h
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq] at he
    exact mul_right_cancel₀ hv (he.symm.trans (by ring))

#print axioms radial_eigenvalue

/-- Lemma 9.3(iv) (lem:shear).
Apply the spectral theorem and invariance of the Euclidean operator
norm under orthogonal conjugation to the diagonal of eigenvalues. -/
theorem radial_spectral_norm (u : Point 2)
    (hr : |1 - 2 * (1 + ‖u‖ ^ 2)⁻¹ * ‖u‖ ^ 2| ≤ 1) :
    ‖radialFactor u‖ ≤ 1 := by
  have hA : (radialFactor u).IsHermitian := by
    rw [IsHermitian,conjTranspose_eq_transpose_of_trivial,radialFactor,transpose_sub,
      transpose_one,transpose_smul,transpose_vecMulVec]
  rw [hA.spectral_theorem,Unitary.conjStarAlgAut_apply,← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul,l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  change ‖hA.eigenvalues i‖ ≤ 1
  rw [Real.norm_eq_abs]
  rcases radial_eigenvalue u hA i with h | h
  · rw [h,abs_one]
  · rwa [h]

#print axioms radial_spectral_norm

/-- Lemma 9.3(iv) (lem:shear), first fact after eq:shear-differential.
The quarter turn is orthogonal and its operator norm is one. -/
theorem rotation_orthogonal : Jᵀ * J = 1 ∧ ‖J‖ = 1 := by
  have ht : Jᵀ * J = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J,Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨ht,CStarRing.norm_of_mem_unitary ?_⟩
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  exact ⟨ht,mul_eq_one_comm.mp ht⟩

#print axioms rotation_orthogonal

/-- Lemma 9.3(iv) (lem:shear). Use 2‖u‖ ≤ d
and the absolute radial eigenvalue bound. For the operator norm
insert the diagonalization of the symmetric factor. -/
theorem profile_bounds_original (u : Point 2) :
    ‖H u‖ ≤ 1 ∧ ‖fderiv ℝ H u‖ ≤ 2 ∧ ‖fderiv ℝ H u u‖ ≤ 1 := by
  let d := 1 + ‖u‖ ^ 2
  obtain ⟨hD,hDu⟩ := shear_differential u
  obtain ⟨_,hJ⟩ := rotation_orthogonal
  have hd : 1 ≤ d := le_add_of_nonneg_right (sq_nonneg _)
  have hp : 0 < d := zero_lt_one.trans_le hd
  have hu : 2 * ‖u‖ ≤ d := by unfold d; nlinarith [sq_nonneg (‖u‖ - 1)]
  have hr : |1 - 2 * d⁻¹ * ‖u‖ ^ 2| ≤ 1 := by
    rw [abs_le, mul_right_comm (2 : ℝ), ← div_eq_mul_inv]
    constructor
    · rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,div_le_iff₀ hp]
      unfold d
      linarith
    · exact sub_le_self _ (by positivity)
  have hn : ‖H u‖ ≤ 1 := by
    change ‖(2 * d⁻¹) • act₂ J u‖ ≤ 1
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    have hm := (act₂ J).le_opNorm u
    rw [← Matrix.cstar_norm_def,hJ,one_mul] at hm
    refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * d⁻¹)).trans ?_
    rw [mul_right_comm,← div_eq_mul_inv,div_le_iff₀ hp,one_mul]
    exact hu
  refine ⟨hn,?_,?_⟩
  · change fderiv ℝ H u = (2 * d⁻¹) • act₂ (J * radialFactor u) at hD
    rw [hD,norm_smul,Real.norm_of_nonneg (by positivity),← Matrix.cstar_norm_def]
    have hmul := norm_mul_le J (radialFactor u)
    rw [hJ,one_mul] at hmul
    exact (mul_le_of_le_one_right (by positivity) (hmul.trans (radial_spectral_norm u hr))).trans
      (mul_le_of_le_one_right (by norm_num) (inv_le_one_of_one_le₀ hd))
  · rw [hDu,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans hn

#print axioms profile_bounds_original

/-- Lemma 9.3 (lem:shear). All four conclusions
for the arbitrary maps and equations of Setting 9.2. -/
theorem shear_original (j : Mat 2) (e : ℝ → Point 2) (b : Point 2 → Mat 3) (h : Point 2 → Point 2)
    (hdata : ShearData j e b h) (u : Point 2) :
    (b u = (b u)ᵀ ∧ (b u).PosDef ∧ (b u)⁻¹ = inverseMatrix u) ∧
    (∀ w : Point 3, (1 + ‖u‖)⁻¹ ^ 2 * ‖w‖^2 ≤ ⟪w,act₃ (b u) w⟫ ∧
      ⟪w,act₃ (b u) w⟫ ≤ (1 + ‖u‖)^2 * ‖w‖^2) ∧
    (∀ v : Point 2, ‖u-v‖ ≤ ‖b u - b v‖ ∧
      ‖b u - b v‖ ≤ (1 + ‖u‖ + ‖v‖) * ‖u-v‖) ∧
    (‖h u‖ ≤ 1 ∧ ‖fderiv ℝ h u‖ ≤ 2 ∧ ‖fderiv ℝ h u u‖ ≤ 1) := by
  obtain ⟨rfl,_,hb,hh⟩ := hdata
  rw [show b = B from funext hb,show h = H from funext hh]
  obtain ⟨_,_,hs,hp⟩ := shear_gram u
  obtain ⟨_,hi,hform⟩ := inverse_factor u
  refine ⟨⟨hs,hp,hi.trans hform⟩,?_,?_,?_⟩
  · intro w
    obtain ⟨hl,he,hu⟩ := shear_ellipticity_original u w
    exact ⟨hl.trans_eq he,hu⟩
  · exact fun v ↦ ⟨difference_lower u v,difference_upper u v⟩
  · exact profile_bounds_original u

#check @shear_original
#print axioms shear_original

end DefinableGradient.Shear
