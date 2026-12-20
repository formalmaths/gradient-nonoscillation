module

public import DefinableGradient.HolderOriginalCircle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.4 (nri:holderexample), the normalization differential -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

open Time

/-- Proposition 9.4(ix) (nri:holderexample). Differentiating
the normalization gives the projection onto the orthogonal complement
of the radius, divided by its length. -/
theorem shear_unit_formula {x : Point 3} (hx : x ≠ 0) :
    DifferentiableAt ℝ unitMap x ∧ ∀ v,
      fderiv ℝ unitMap x v = ‖x‖⁻¹ • (v - ⟪unitMap x, v⟫ • unitMap x) := by
  have hn := norm_ne_zero_iff.mpr hx
  have hd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hd
  have hi := (hasDerivAt_inv hn).comp_hasFDerivAt x hd
  have hu := (hi.smul (hasFDerivAt_id x)).congr_of_eventuallyEq (f₁ := unitMap) (by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact unitMap_of_ne hy)
  refine ⟨hu.differentiableAt,?_⟩
  intro v
  rw [hu.fderiv,unitMap_of_ne hx,real_inner_smul_left]
  simp only [id,Function.comp_apply,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply,coe_innerSL_apply,smul_eq_mul,two_smul]
  rw [smul_sub,sub_eq_add_neg,smul_smul,smul_smul,← neg_smul]
  congr 2
  field_simp
  ring

#print axioms shear_unit_formula

/-- Proposition 9.4(ix) (nri:holderexample). An orthogonal
projection is contractive and attains its norm on any nonzero vector
orthogonal to the radius. -/
theorem shear_unit_norm {x : Point 3} (hx : x ≠ 0) :
    ‖fderiv ℝ unitMap x‖ = ‖x‖⁻¹ := by
  have h := (shear_unit_formula hx).2
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [h,norm_smul,Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm v,norm_smul,norm_unitMap hx,
      mul_one,Real.norm_eq_abs,sq_abs]
    nlinarith [sq_nonneg ⟪unitMap x,v⟫]
  · obtain ⟨v,hv,ho⟩ : ∃ v : Point 3, v ≠ 0 ∧ ⟪x,v⟫ = 0 := by
      by_cases hz : x 0 = 0
      · refine ⟨triple 1 0,fun h ↦ one_ne_zero (congrArg (fun w : Point 3 ↦ w 0) h),?_⟩
        simp [triple,PiLp.inner_apply,Fin.sum_univ_three,hz]
      · refine ⟨toLp 2 ![-x 1,x 0,0],fun h ↦ hz (congrArg (fun w : Point 3 ↦ w 1) h),?_⟩
        simp [PiLp.inner_apply,Fin.sum_univ_three]
        ring
    have hle := (fderiv ℝ unitMap x).le_opNorm v
    rw [h,unitMap_of_ne hx,real_inner_smul_left,ho,mul_zero,zero_smul,sub_zero,norm_smul,
      Real.norm_of_nonneg (by positivity)] at hle
    exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hv)

#print axioms shear_unit_norm

/-- Proposition 9.4(ix) (nri:holderexample), eq:power-sphere. Cancel
the positive common factor and apply the chain rule to (1,u). -/
theorem shear_sphere_deriv {θ : ℝ → Point 3} {u : ℝ → Point 2} {t : ℝ} {v : Point 2}
    (he : ∀ᶠ r in 𝓝 t, ∃ a > (0 : ℝ), θ r = a • triple 1 (u r)) (hu : HasDerivAt u v t) :
    unitMap (θ t) = unitMap (triple 1 (u t)) ∧ ‖deriv (unitMap ∘ θ) t‖ ≤ ‖v‖ := by
  let p := fun r ↦ triple 1 (u r)
  have hp (r) : p r ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun w : Point 3 ↦ w 0) h)
  have hunit : unitMap ∘ θ =ᶠ[𝓝 t] unitMap ∘ p := by
    filter_upwards [he] with r hr
    obtain ⟨a,ha,h⟩ := hr
    change θ r = a • p r at h
    simp only [Function.comp_apply,h,unitMap_of_ne (smul_ne_zero ha.ne' (hp r)),
      unitMap_of_ne (hp r),norm_smul,Real.norm_of_nonneg ha.le,smul_smul]
    rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]
  have hd := ((shear_unit_formula (hp t)).1.hasFDerivAt.comp_hasDerivAt t
    (triple_deriv (hasDerivAt_const t (1 : ℝ)) hu)).congr_of_eventuallyEq hunit
  refine ⟨hunit.eq_of_nhds,?_⟩
  rw [hd.deriv]
  have hb := (fderiv ℝ unitMap (p t)).le_opNorm (triple 0 v)
  have h1 : 1 ≤ ‖p t‖ := by simpa using (triple_bounds 1 (u t)).1
  have hv : ‖triple 0 v‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [triple_norm_sq,zero_pow (by norm_num : 2 ≠ 0),zero_add]
  rw [shear_unit_norm (hp t),hv] at hb
  exact hb.trans (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1))

#print axioms shear_sphere_deriv

end DefinableGradient.Examples
