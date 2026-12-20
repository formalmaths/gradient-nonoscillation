module

public import DefinableGradient.DiskMetricPhysical

/-! # Uniform constants for the physical metric comparison -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

/-- Lemma 3.16 (lem:disk-metric, eq:disk:physical), combine
eq:disk:shape with the pullback bound and the two small coefficients
aχ and a‖DN‖. The last input is the retained part of eq:disk:source. -/
theorem shape_terms {P χ a c Z N F T δ X : ℝ}
    (hp : 0 < P) (hχ : 0 ≤ χ) (hc : 0 ≤ c) (hz : 0 ≤ Z)
    (hn : 0 ≤ N) (ht : T ≤ P * (c + a * Z))
    (hw : a * χ ≤ δ) (hf : a * F ≤ δ)
    (hs : χ * c + N ≤ X + δ * Z) :
    N + χ * T + a * F * Z ≤ (P + 1) * (X + 2 * δ * Z) := by
  have h₁ : χ * T ≤ P * (χ * c + δ * Z) := by
    refine (mul_le_mul_of_nonneg_left ht hχ).trans ?_
    rw [mul_left_comm,mul_add χ c,mul_left_comm χ a,← mul_assoc a]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hw hz)) hp.le
  have h₂ := (le_add_of_nonneg_right hn).trans hs
  have h₃ := (le_add_of_nonneg_left (mul_nonneg hχ hc)).trans hs
  refine (add_le_add (add_le_add h₃ (h₁.trans (mul_le_mul_of_nonneg_left
    (add_le_add h₂ le_rfl) hp.le))) (mul_le_mul_of_nonneg_right hf hz)).trans ?_
  exact le_of_eq (by ring)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:physical), final scalar
collection. Both constants are independent of the tolerance. -/
theorem combine {P H L κ δ ε D Z F : ℝ} (hp : 0 < P) (hh : 0 < H)
    (he : (2 * (P * H * (P + 1)) + 1) * δ = ε)
    (hf : F ≤ (P + 1) * (L * D + 2 * δ * Z)) :
    P * H * F + (κ * D + δ * Z) ≤ (P * H * (P + 1) * L + κ) * D + ε * Z := by
  refine (add_le_add (mul_le_mul_of_nonneg_left hf (mul_pos hp hh).le) le_rfl).trans_eq ?_
  rw [← he]
  ring

#print axioms shape_terms
#print axioms combine

end DefinableGradient.NormalChart.DiskMetric
