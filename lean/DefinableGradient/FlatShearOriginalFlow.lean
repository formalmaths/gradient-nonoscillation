module

public import DefinableGradient.FlatShearOriginalCurve
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.5 (prop:flat-shear), orthogonality and the quartic potential -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Flat
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

variable {ρ : ℝ → ℝ} {v : Point 3 → Point 2}
variable {a : ℝ → ℝ} {c : ℝ → Point 2} {θ : ℝ → Point 3} {t : ℝ}

/-- Proposition 9.5 (prop:flat-shear, eq:flat-gradient).
The rotation is orthogonal to the transverse coordinate. -/
theorem curve_orth (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hv : ∀ x y, x ≠ 0 → v (triple x y) =
      (2 * x⁻¹ * (ρ x) ^ 2 * ((ρ x) ^ 2 + ‖y‖ ^ 2)⁻¹) • rot y)
    (hθ : ∀ t ∈ Ioi (0 : ℝ), a t = (1 + 2 * t) ^ (-(1 : ℝ) / 2) ∧
      c t = ρ (a t) • E (Real.log (a t)) ∧ θ t = triple (a t) (c t)) (ht : t ∈ Ioi (0 : ℝ)) :
    ⟪c t, v (θ t)⟫ = (a t)⁻¹ * ⟪c t, rot (c t)⟫ ∧ ⟪c t, v (θ t)⟫ = 0 := by
  have ha := (curve_values hρ hθ ht).1
  have hv' := (eq_inv_smul_iff₀ ha.ne').mpr (curve_v hρ hv hθ ht)
  rw [hv', real_inner_smul_right, rotation_orth, mul_zero]
  exact ⟨rfl, rfl⟩

/-- Proposition 9.5 (prop:flat-shear, eq:flat-gradient).
Differentiate the quartic and the squared Euclidean norm in coordinates. -/
theorem gradient_quartic {F : Point 3 → ℝ}
    (hF : ∀ x y, F (triple x y) = x ^ 4 / 4 + ‖y‖ ^ 2 / 2) (x : ℝ) (y : Point 2) :
    gradient F (triple x y) = triple (x^3) y := by
  let p := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ)
  have he : F = fun u ↦ (4 : ℝ)⁻¹ * (p 0 u)^4 + (2 : ℝ)⁻¹ * ((p 1 u)^2 + (p 2 u)^2) := by
    funext u
    obtain ⟨x',y',rfl⟩ := triple_cases u
    rw [hF, sq2, div_eq_inv_mul, div_eq_inv_mul]
    rfl
  have h₁ := (((p 0).hasFDerivAt (x := triple x y)).pow 4).const_mul (4 : ℝ)⁻¹
  have h₂ := ((((p 1).hasFDerivAt (x := triple x y)).pow 2).add
    (((p 2).hasFDerivAt (x := triple x y)).pow 2)).const_mul (2 : ℝ)⁻¹
  apply HasGradientAt.gradient
  rw [he, hasGradientAt_iff_hasFDerivAt]
  convert h₁.add h₂ using 1
  apply ContinuousLinearMap.ext
  intro u
  rw [InnerProductSpace.toDual_apply_apply]
  simp [p, triple, PiLp.inner_apply, Fin.sum_univ_three, smul_apply]
  ring

/-- Proposition 9.5 (prop:flat-shear, part (vi)).
Apply Lemma 9.3's inverse to the gradient, using orthogonality to eliminate the dot product. -/
theorem flow {F : Point 3 → ℝ}
    (hF : ∀ x y, F (triple x y) = x ^ 4 / 4 + ‖y‖ ^ 2 / 2)
    (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hv : ∀ x y, x ≠ 0 → v (triple x y) =
      (2 * x⁻¹ * (ρ x) ^ 2 * ((ρ x) ^ 2 + ‖y‖ ^ 2)⁻¹) • rot y)
    (hθ : ∀ t ∈ Ioi (0 : ℝ), a t = (1 + 2 * t) ^ (-(1 : ℝ) / 2) ∧
      c t = ρ (a t) • E (Real.log (a t)) ∧ θ t = triple (a t) (c t)) (ht : t ∈ Ioi (0 : ℝ)) :
    HasDerivAt θ (-metricGradient (B ∘ v) F (θ t)) t := by
  have hg : gradient F (θ t) = triple ((a t)^3) (c t) := by
    rw [(hθ t ht).2.2, gradient_quartic hF]
  have hd := triple_deriv (curve_a hρ hθ ht) (curve_c hρ hθ ht)
  have he : θ =ᶠ[𝓝 t] (fun r ↦ triple (a r) (c r)) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr using (hθ r hr).2.2
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  have hpow : (a t)^3 • v (θ t) = (a t)^2 • rot (c t) := by
    rw [pow_succ, mul_smul, curve_v hρ hv hθ ht]
  rw [metricGradient, hg, Function.comp_apply,
    shear_inverse_orthogonal _ _ _ (curve_orth hρ hv hθ ht).2, hpow,
    ← neg_add']
  ext i
  fin_cases i <;> rfl


#print axioms curve_orth
#print axioms gradient_quartic
#print axioms flow

end DefinableGradient.Examples.Flat
