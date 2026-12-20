module

public import DefinableGradient.EscapeOriginalDecay
public import DefinableGradient.EscapeOriginalSplit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Combine the two powers of decay in the ambient Euclidean radius -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Escape
open Shear
local notation "act" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)

variable {k l : ℕ} {A : Mat 2} {s : ℝ → ℝ} {d : Point 3 → ℝ} {v : Point 3 → Point 2}
    {M : Point 3 → Mat 3}

/-- Proposition 9.6 (prop:metric), eq:escape-combined. Both
longitudinal and transverse powers exceed the requested exponent.
Use the product radius on the whole space. -/
theorem product_decay {a b : ℕ} {p Q r u R : ℝ}
    (hp : 0 ≤ p) (hQ : 0 ≤ Q) (hr : 1 ≤ r) (hu : 1 ≤ u) (hR : 1 ≤ R)
    (hru : R ≤ r * u) (ha : p ≤ a) (hb : p ≤ b) :
    Q * (r ^ a)⁻¹ * (u ^ b)⁻¹ ≤ Q * R ^ (-p) := by
  rw [mul_assoc,← mul_inv,Real.rpow_neg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ hQ
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  refine (Real.rpow_le_rpow (by positivity) hru hp).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul (by simpa using Real.rpow_le_rpow_of_exponent_le hr ha)
    (by simpa using Real.rpow_le_rpow_of_exponent_le hu hb) (by positivity) (by positivity)

#print axioms product_decay

/-- Proposition 9.6 (prop:metric), eq:escape-combined. Apply the
two component bounds to the norm of Dv and combine their constants. -/
theorem combined (hs : ∀ x, s x = Real.sqrt (1 + x ^ 2)) (hk : 0 < k) (hl : 0 < l)
    {m : ℝ} (hm : 0 < m) (hkl : m ≤ (min (k + 1) (2 * l - 1) : ℕ))
    (ha : A = J - (k : ℝ) • (1 : Mat 2)) (hv : ∀ x y, d (triple x y) =
    (1 + x ^ 2) * (1 + (1 + x ^ 2) ^ k * ‖y‖ ^ 2) ^ l ∧
    v (triple x y) = ((2 : ℝ) ^ l * x * (d (triple x y))⁻¹) • act A y)
    (hd : Differentiable ℝ v) (w : Point 3) :
    ‖v w‖ ≤ K k l ∧ (1 ≤ ‖w‖ → ‖v w‖ ≤ K k l * ‖w‖ ^ (-m) ∧
      ‖fderiv ℝ v w‖ ≤ (2 * (k : ℝ) + 2) * K k l * ‖w‖⁻¹) := by
  obtain ⟨x,y,rfl⟩ := triple_cases w
  let z := s x ^ k • y
  have h1 := (root_scale hs x).2.1
  have hu : 1 ≤ weight z := le_add_of_nonneg_right (norm_nonneg _)
  have hR := (le_max_right _ _).trans (scale hs hv x y).2
  have hK : 0 < K k l := by unfold K; positivity
  have hb := value_bound hs hl ha hv x y
  constructor
  · refine hb.trans ?_
    have h0 := product_decay (a := k+1) (b := 2*l-1) (p := 0) le_rfl hK.le h1 hu
      le_rfl ((le_max_left _ _).trans (scale hs hv x y).2)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    simpa using h0
  intro h
  rw [Nat.cast_min] at hkl
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hkl
  refine ⟨hb.trans (product_decay hm.le hK.le h1 hu h hR h₁ h₂),?_⟩
  obtain ⟨hdx,hdy⟩ := partial_bounds hs hk hl ha hv x y
  have hh := (split_norm (hd _) (dx hs hk hl hv x y) (dy hs hl hv x y)).2
  rw [← (dx hs hk hl hv x y).deriv,← (dy hs hl hv x y).fderiv] at hh
  have h₁' := product_decay (a := k+2) (b := 2*l-1) zero_le_one
    (show 0 ≤ (2 * (k : ℝ)+1) * K k l by positivity) h1 hu h hR
    (by exact_mod_cast (show 1 ≤ k+2 by omega)) (by exact_mod_cast (show 1 ≤ 2*l-1 by omega))
  have h₂' := product_decay (a := 1) (b := 2*l) zero_le_one hK.le h1 hu h hR
    (by simp) (by exact_mod_cast (show 1 ≤ 2*l by omega))
  rw [pow_one] at h₂'
  exact (hh.trans (add_le_add (hdx.trans h₁') (hdy.trans h₂'))).trans_eq
    (by rw [Real.rpow_neg_one]; ring)

#print axioms combined

end DefinableGradient.Examples.Escape
