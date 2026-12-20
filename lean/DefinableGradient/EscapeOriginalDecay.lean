module

public import DefinableGradient.EscapeOriginalPartials
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # The profile bounds imply the required componentwise decay -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Escape
open Shear
local notation "act" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)

variable {k l : ℕ} {A : Mat 2} {s : ℝ → ℝ} {d : Point 3 → ℝ} {v : Point 3 → Point 2}
    {M : Point 3 → Mat 3}

/-- Proposition 9.6 (prop:metric), eq:escape-v and eq:escape-vy.
For |x| ≤ r the longitudinal scalar loses at most one power of r. -/
theorem scalar_decay {x r : ℝ} (hr : 0 < r) (hx : |x| ≤ r) (n : ℕ) :
    ‖x * (r ^ (n+1))⁻¹‖ ≤ (r ^ n)⁻¹ := by
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (r ^ (n+1))⁻¹)).trans_eq
    (by rw [pow_succ]; field_simp)

#print axioms scalar_decay

/-- Proposition 9.6 (prop:metric), eq:escape-v. Use the scaled
profile and its decay with exponent 1−2ℓ. -/
theorem value_bound (hs : ∀ x, s x = Real.sqrt (1 + x ^ 2)) (hl : 0 < l)
    (ha : A = J - (k : ℝ) • (1 : Mat 2)) (hv : ∀ x y, d (triple x y) =
    (1 + x ^ 2) * (1 + (1 + x ^ 2) ^ k * ‖y‖ ^ 2) ^ l ∧
    v (triple x y) = ((2 : ℝ) ^ l * x * (d (triple x y))⁻¹) • act A y)
    (x : ℝ) (y : Point 2) :
    let r := s x
    let z := r ^ k • y
    ‖v (triple x y)‖ ≤ K k l * (r ^ (k+1))⁻¹ * (weight z ^ (2*l-1))⁻¹ := by
  intro r z
  obtain ⟨_,hr,hx,_⟩ := root_scale hs x
  rw [(scale hs hv x y).1,norm_smul]
  exact (mul_le_mul (scalar_decay (zero_lt_one.trans_le hr) hx (k+1))
    (profile_bounds hl ha z).1 (norm_nonneg _) (by positivity)).trans_eq (by unfold z r; ring)

#print axioms value_bound

/-- Proposition 9.6 (prop:metric), eq:escape-vy. Bound the two
terms in the scaled longitudinal derivative using 0 ≤ p ≤ 1 and
|z| ≤ u(z). -/
theorem derivative_factor (hl : 0 < l) (ha : A = J - (k : ℝ) • (1 : Mat 2))
    (z : Point 2) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ‖(1 - ((k : ℝ) + 2) * p) • profile l A z +
        ((k : ℝ) * p) • fderiv ℝ (profile l A) z z‖ ≤
      (2 * (k : ℝ) + 1) * (K k l * (weight z ^ (2*l-1))⁻¹) := by
  have hK : 0 < K k l := by unfold K; positivity
  have hu : 0 < weight z := by unfold weight; positivity
  have h₁ : |1 - ((k:ℝ)+2) * p| ≤ k+1 := by
    rw [abs_le]
    constructor <;> nlinarith [hp.1,hp.2,Nat.cast_nonneg (α := ℝ) k]
  have h₂ : |(k:ℝ) * p| ≤ k := by
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hp.1)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hp.2
  obtain ⟨hh,hd⟩ := profile_bounds hl ha z
  have hz := (fderiv ℝ (profile l A) z).le_opNorm z
  have hb : ‖fderiv ℝ (profile l A) z z‖ ≤ K k l * (weight z ^ (2*l-1))⁻¹ := by
    refine (hz.trans (mul_le_mul hd (show ‖z‖ ≤ weight z from
      le_add_of_nonneg_left zero_le_one) (norm_nonneg _) (by positivity))).trans_eq ?_
    rw [show weight z ^ (2*l) = weight z ^ (2*l-1) * weight z by
      rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ 2*l)]]
    field_simp
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul h₁ hh (norm_nonneg _) (by positivity))
    (mul_le_mul h₂ hb (norm_nonneg _) (by positivity))).trans_eq (by ring)

#print axioms derivative_factor

/-- Proposition 9.6 (prop:metric), eq:escape-vy. Apply both
derivative identities to obtain their separate operator norm bounds. -/
theorem partial_bounds (hs : ∀ x, s x = Real.sqrt (1 + x ^ 2)) (hk : 0 < k) (hl : 0 < l)
    (ha : A = J - (k : ℝ) • (1 : Mat 2)) (hv : ∀ x y, d (triple x y) =
    (1 + x ^ 2) * (1 + (1 + x ^ 2) ^ k * ‖y‖ ^ 2) ^ l ∧
    v (triple x y) = ((2 : ℝ) ^ l * x * (d (triple x y))⁻¹) • act A y)
    (x : ℝ) (y : Point 2) :
    let r := s x
    let z := r ^ k • y
    ‖deriv (fun t ↦ v (triple t y)) x‖ ≤
      (2*(k : ℝ)+1) * K k l * (r ^ (k+2))⁻¹ * (weight z ^ (2*l-1))⁻¹ ∧
    ‖fderiv ℝ (fun u ↦ v (triple x u)) y‖ ≤ K k l * r⁻¹ * (weight z ^ (2*l))⁻¹ := by
  intro r z
  obtain ⟨he,hr,hx,_⟩ := root_scale hs x
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hp : x^2 * (r^2)⁻¹ ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity,?_⟩
    rw [← div_eq_mul_inv,div_le_one (by positivity)]
    exact (le_add_of_nonneg_left zero_le_one).trans_eq he.symm
  constructor
  · rw [(dx hs hk hl hv x y).deriv,norm_smul,Real.norm_of_nonneg
      (inv_nonneg.mpr (pow_nonneg hr'.le (k+2)))]
    exact (mul_le_mul_of_nonneg_left (derivative_factor hl ha z hp)
      (by positivity : 0 ≤ (r ^ (k+2))⁻¹)).trans_eq (by ring)
  rw [(dy hs hl hv x y).fderiv,norm_smul]
  have h := scalar_decay hr' hx 1
  rw [pow_one] at h
  exact (mul_le_mul h (profile_bounds hl ha z).2 (norm_nonneg _) (by positivity)).trans_eq
    (by ring)

#print axioms partial_bounds

end DefinableGradient.Examples.Escape
