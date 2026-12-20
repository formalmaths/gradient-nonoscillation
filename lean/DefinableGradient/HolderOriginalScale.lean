module

public import DefinableGradient.AnnularFailures
public import DefinableGradient.ShearOriginal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.4 (nri:holderexample), normalization of the shear -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

/-- Proposition 9.4 (nri:holderexample). Canonical splitting ℝ³ = ℝ × ℝ². -/
theorem triple_cases (w : Point 3) : ∃ x y, w = triple x y := by
  refine ⟨w 0,toLp 2 ![w 1,w 2],?_⟩
  ext i
  fin_cases i <;> rfl

#print axioms triple_cases

/-- Proposition 9.4 (nri:holderexample). The Euclidean product norm. -/
theorem triple_norm_sq (x : ℝ) (y : Point 2) :
    ‖triple x y‖ ^ 2 = x ^ 2 + ‖y‖ ^ 2 := by
  rw [sq3,sq2,← add_assoc]
  rfl

#print axioms triple_norm_sq

/-- Proposition 9.4 (nri:holderexample). Both projections are contractions. -/
theorem triple_bounds (x : ℝ) (y : Point 2) :
    |x| ≤ ‖triple x y‖ ∧ ‖y‖ ≤ ‖triple x y‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),triple_norm_sq,sq_abs]
  exact ⟨le_add_of_nonneg_right (sq_nonneg _),le_add_of_nonneg_left (sq_nonneg _)⟩

#print axioms triple_bounds

/-- Proposition 9.4 (nri:holderexample), Lemma 9.3 specialized to the
explicit maps of Setting 9.2. -/
theorem shear_equations : ShearData J E B H := ⟨rfl,fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl⟩

#print axioms shear_equations

variable {k : ℕ} {v : Point 3 → Point 2}
/-- Proposition 9.4 (nri:holderexample), eq:power-scale. Factor off
the longitudinal power, including the sign of x when k is odd. -/
theorem power_scale (hk : 2 ≤ k) (hv :
    ∀ x y, triple x y ≠ 0 →
      v (triple x y) = (2 * x ^ (2 * k - 1) * (x ^ (2 * k) + ‖y‖ ^ 2)⁻¹) • rot y)
    {x : ℝ} (hx : x ≠ 0) (y : Point 2) :
    v (triple x y) = x^(k-1) • H ((x^k)⁻¹ • y) := by
  have hne : triple x y ≠ 0 := fun h ↦ hx (congrArg (fun w : Point 3 ↦ w 0) h)
  have he : x ^ (2 * k - 1) = x^(k-1) * x^k := by
    rw [← pow_add, show k - 1 + k = 2*k - 1 by omega]
  rw [hv _ _ hne,he,mul_comm 2 k,pow_mul,H,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,map_smul,smul_smul,smul_smul]
  change _ = _ • rot y
  congr 1
  rw [inv_pow,← div_eq_inv_mul,one_add_div (by positivity : (x^k)^2 ≠ 0)]
  field_simp

#print axioms power_scale

/-- Proposition 9.4 (nri:holderexample). The power
field vanishes on x = 0 and its norm is controlled by the factor in
eq:power-scale using the profile estimate of Lemma 9.3(iv). -/
theorem power_bound (hk : 2 ≤ k) (hv0 : v 0 = 0) (hv :
    ∀ x y, triple x y ≠ 0 →
      v (triple x y) = (2 * x ^ (2 * k - 1) * (x ^ (2 * k) + ‖y‖ ^ 2)⁻¹) • rot y) :
    (∀ y, v (triple 0 y) = 0) ∧ ∀ x y, ‖v (triple x y)‖ ≤ |x|^(k-1) := by
  have hz (y : Point 2) : v (triple 0 y) = 0 := by
    by_cases h : triple 0 y = 0
    · rwa [h]
    rw [hv _ _ h,zero_pow (by omega : 2*k-1 ≠ 0),mul_zero,zero_mul,zero_smul]
  refine ⟨hz,?_⟩
  intro x y
  by_cases h : x = 0
  · rw [h,hz,norm_zero]
    positivity
  rw [power_scale hk hv h,norm_smul,Real.norm_eq_abs,abs_pow]
  exact mul_le_of_le_one_right (by positivity) (profile_bounds_original _).1

#print axioms power_bound

/-- Proposition 9.4(iv) (nri:holderexample).
Compare with B(0) by Lemma 9.3(iii) and use the unit ball bound. -/
theorem power_order (hk : 2 ≤ k) (hv0 : v 0 = 0) (hv :
    ∀ x y, triple x y ≠ 0 →
      v (triple x y) = (2 * x ^ (2 * k - 1) * (x ^ (2 * k) + ‖y‖ ^ 2)⁻¹) • rot y)
    (w : Point 3) (hw : ‖w‖ ≤ 1) : ‖(B ∘ v) w - 1‖ ≤ 2 * ‖w‖^(k-1) := by
  obtain ⟨x,y,rfl⟩ := triple_cases w
  have he : B 0 = 1 := by
    ext i l
    fin_cases i <;> fin_cases l <;> simp [B]
  have hb := (power_bound hk hv0 hv).2 x y
  have hu := hb.trans (pow_le_pow_left₀ (abs_nonneg _) (triple_bounds x y).1 (k-1))
  have h1 := hu.trans (pow_le_one₀ (norm_nonneg _) hw)
  have h := ((shear_original _ _ _ _ shear_equations (v (triple x y))).2.2.1 0).2
  rw [he,norm_zero,add_zero,sub_zero] at h
  exact h.trans (mul_le_mul (by linarith) hu (norm_nonneg _) zero_le_two)

#print axioms power_order

end DefinableGradient.Examples
