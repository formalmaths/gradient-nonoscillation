module

public import DefinableGradient.Barrier
public import DefinableGradient.FiberDifferentiation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Tangent identities and angular cost on the negative level -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace DefinableGradient.Barrier
open InnerProductSpace
variable {k : ℕ+} {G : Point k → ℝ} {A R a r : ℝ}

/-- Lemma 2.56 (nri:s2:tangent). Differentiate the unit-sphere equation
and the negative-level equation on a horizontal slice of the selected open cell. -/
theorem angular_tangent {v : ℝ → Point k} (ha : 0 < a) (hr : 0 < r)
    (hv : DifferentiableAt ℝ v a) (hG : DifferentiableAt ℝ G (r • v a))
    (he : ∀ᶠ t in 𝓝 a, ‖v t‖ = 1 ∧ G (r • v t) = -r ^ 2 / t) :
    ⟪v a,deriv v a⟫ = 0 ∧ ⟪gradient G (r • v a),deriv v a⟫ = r * (a ^ 2)⁻¹ := by
  have hunit : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) (2 * ⟪v a,deriv v a⟫) a := by
    apply hv.hasDerivAt.norm_sq.congr_of_eventuallyEq
    filter_upwards [he] with t ht
    rw [ht.1,one_pow]
  have horth := hunit.unique (hasDerivAt_const a 1)
  have hgrad := hG.hasFDerivAt.comp_hasDerivAt a (hv.hasDerivAt.const_smul r)
  have hlevel : HasDerivAt (fun t : ℝ ↦ -r ^ 2 / t)
      (fderiv ℝ G (r • v a) (r • deriv v a)) a :=
    hgrad.congr_of_eventuallyEq (he.mono fun _ ht ↦ ht.2.symm)
  have hquot := hasDerivAt_inv ha.ne'
  have hrat : HasDerivAt (fun t : ℝ ↦ -r ^ 2 / t) (-r ^ 2 * (-(1 / a ^ 2))) a := by
    simpa only [div_eq_mul_inv,one_mul] using hquot.const_mul (-r ^ 2)
  have h := hlevel.unique hrat
  rw [map_smul,smul_eq_mul,← inner_gradient_left] at h
  exact ⟨by linarith, by field_simp at h ⊢; nlinarith⟩

/-- Lemma 2.56 (nri:s2:angular-cost), project the gradient against the
sphere tangent and apply Cauchy–Schwarz and the defining strict violation. -/
theorem angular_cost (v p d : Point k) (hr : 0 < r) (ha : 0 < a)
    (hort : ⟪v, d⟫ = 0) (hlevel : ⟪p, d⟫ = r * (a ^ 2)⁻¹)
    (hviol : ‖p - ⟪v, p⟫ • v‖ < r * Real.sqrt A * a⁻¹) :
    r * (a ^ 2)⁻¹ ≤ ‖p - ⟪v, p⟫ • v‖ * ‖d‖ ∧
      ‖p - ⟪v, p⟫ • v‖ * ‖d‖ ≤ a⁻¹ * r * Real.sqrt A * ‖d‖ ∧
      1 ≤ a * Real.sqrt A * ‖d‖ := by
  have he : ⟪p - ⟪v, p⟫ • v,d⟫ = r * (a ^ 2)⁻¹ := by
    rw [inner_sub_left,real_inner_smul_left,hort,mul_zero,sub_zero,hlevel]
  have h₁ := he ▸ real_inner_le_norm (p - ⟪v, p⟫ • v) d
  have h₂ : ‖p - ⟪v, p⟫ • v‖ * ‖d‖ ≤ a⁻¹ * r * Real.sqrt A * ‖d‖ :=
    (mul_le_mul_of_nonneg_right hviol.le (norm_nonneg _)).trans_eq (by ring)
  refine ⟨h₁,h₂,?_⟩
  have h := h₁.trans h₂
  field_simp at h
  nlinarith

/-- Lemma 2.56 (nri:s2:angular-cost), send the radius to zero at a
fixed base parameter and pass the lower bound to the limiting derivative. -/
theorem angular_cost_limit {d : ℝ → Point k} {h' : Point k}
    (hcost : ∀ᶠ r in 𝓝[>] (0 : ℝ), 1 ≤ a * Real.sqrt A * ‖d r‖)
    (hl : Tendsto d (𝓝[>] 0) (𝓝 h')) : 1 ≤ a * Real.sqrt A * ‖h'‖ :=
  ge_of_tendsto (tendsto_const_nhds.mul hl.norm) hcost

#print axioms angular_tangent
#print axioms angular_cost
#print axioms angular_cost_limit
end DefinableGradient.Barrier
