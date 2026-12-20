module

public import DefinableGradient.HolderOriginalScale
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.4 (nri:holderexample), the two partial derivatives -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

/-- Proposition 9.4 (nri:holderexample), eq:power-partials. The profile
differential exists by the same product rule as in Lemma 9.3(iv). -/
theorem profile_smooth (u : Point 2) : DifferentiableAt ℝ H u := by
  have hd := (hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_add (1 : ℝ)
  have hp : 0 < 1 + ‖u‖^2 := by positivity
  have hi := (hasDerivAt_inv hp.ne').comp_hasFDerivAt u hd
  exact ((hi.const_mul 2).smul
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) J).hasFDerivAt).differentiableAt

#print axioms profile_smooth

variable {k : ℕ} {v : Point 3 → Point 2}

/-- Proposition 9.4(v) (nri:holderexample), eq:power-partials. Differentiate
the scale and the rescaled argument separately and combine both terms. -/
theorem power_dx (hk : 2 ≤ k) (hv :
    ∀ x y, triple x y ≠ 0 →
      v (triple x y) = (2 * x ^ (2 * k - 1) * (x ^ (2 * k) + ‖y‖ ^ 2)⁻¹) • rot y)
    {x : ℝ} (hx : x ≠ 0) (y : Point 2) :
    let z := (x ^ k)⁻¹ • y
    let D := ((k : ℝ) - 1) • H z - (k : ℝ) • fderiv ℝ H z z
    HasDerivAt (fun s ↦ v (triple s y)) (x ^ (k-2) • D) x ∧ ‖D‖ ≤ 2 * (k : ℝ) - 1 := by
  intro z D
  have hk' : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have he : x ^ (k-1) = x ^ (k-2) * x := by
    rw [← pow_succ,show k - 2 + 1 = k - 1 by omega]
  have he' : x ^ k = x ^ (k-1) * x := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have harg : HasDerivAt (fun s : ℝ ↦ (s ^ k)⁻¹ • y) ((-(k : ℝ) / x) • z) x := by
    have h := ((hasDerivAt_pow k x).inv (pow_ne_zero k hx)).smul_const y
    unfold z
    rw [smul_smul,show -(k : ℝ) / x * (x^k)⁻¹ =
      -((k : ℝ) * x^(k-1)) / (x^k)^2 by rw [he']; field_simp]
    exact h
  have hH := (profile_smooth z).hasFDerivAt.comp_hasDerivAt x harg
  have hc := (hasDerivAt_pow (k-1) x).smul hH
  have hcalc : x ^ (k-1) • (fderiv ℝ H z ((-(k : ℝ) / x) • z)) +
      ((↑(k-1) : ℝ) * x ^ (k-1-1)) • H z = x ^ (k-2) • D := by
    rw [map_smul,smul_smul,he,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,
      show x^(k-2)*x*(-(k : ℝ) / x) = x^(k-2)*(-(k : ℝ)) by field_simp]
    unfold D
    module
  refine ⟨?_,?_⟩
  · rw [← hcalc]
    apply hc.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hx] with s hs
    exact power_scale hk hv hs y
  · obtain ⟨hh,_,hD⟩ := profile_bounds_original z
    apply (norm_sub_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ (k : ℝ) - 1),
      Real.norm_of_nonneg (by positivity : 0 ≤ (k : ℝ))]
    nlinarith

#print axioms power_dx

/-- Proposition 9.4(v) (nri:holderexample), eq:power-partials. For the
transverse derivative the two scale factors leave exactly |x|⁻¹. -/
theorem power_dy (hk : 2 ≤ k) (hv :
    ∀ x y, triple x y ≠ 0 →
      v (triple x y) = (2 * x ^ (2 * k - 1) * (x ^ (2 * k) + ‖y‖ ^ 2)⁻¹) • rot y)
    {x : ℝ} (hx : x ≠ 0) (y : Point 2) :
    DifferentiableAt ℝ (fun s ↦ v (triple x s)) y ∧
    ‖fderiv ℝ (fun s ↦ v (triple x s)) y‖ ≤ 2 * |x|⁻¹ := by
  let z := (x ^ k)⁻¹ • y
  have h := ((profile_smooth z).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul (x^k)⁻¹)).const_smul (x^(k-1))
  have hder : HasFDerivAt (fun s ↦ v (triple x s)) (x⁻¹ • fderiv ℝ H z) y := by
    have he : x^(k-1) * (x^k)⁻¹ = x⁻¹ := by
      rw [show x^k = x^(k-1)*x by
        rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)]]
      field_simp
    have hmap : x⁻¹ • fderiv ℝ H z =
        x^(k-1) • (fderiv ℝ H z).comp ((x^k)⁻¹ • ContinuousLinearMap.id ℝ (Point 2)) := by
      apply ContinuousLinearMap.ext
      intro s
      change x⁻¹ • fderiv ℝ H z s = x^(k-1) • fderiv ℝ H z ((x^k)⁻¹ • s)
      rw [map_smul,smul_smul,he]
    rw [hmap]
    apply h.congr_of_eventuallyEq
    exact Eventually.of_forall (power_scale hk hv hx)
  refine ⟨hder.differentiableAt,?_⟩
  rw [hder.fderiv,norm_smul,Real.norm_eq_abs,abs_inv,mul_comm]
  exact mul_le_mul_of_nonneg_right (profile_bounds_original _).2.1 (by positivity)

#print axioms power_dy

end DefinableGradient.Examples
