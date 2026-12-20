module

public import DefinableGradient.FreezePerp

/-! # Unit tests and the constant in the shape estimate -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Freezing
open Matrix Barrier.NoReturn

/-- Lemma 3.11 (nri:freezing, nri:fi:shape), Euclidean duality for
unit pairs (f,l) in the specified order. -/
theorem dual {m k : ℕ} (x : Point (m + k)) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ f : Point m, ∀ l : Point k, ‖concatenate f l‖ = 1 → |⟪concatenate f l, x⟫| ≤ B) :
    ‖x‖ ≤ B := by
  by_cases hx : x = 0
  · rwa [hx,norm_zero]
  have hp := norm_pos_iff.mpr hx
  have hh (y : Point (m + k)) (hy : ‖y‖ = 1) : |⟪y, x⟫| ≤ B := by
    obtain ⟨⟨f,l⟩,rfl⟩ := (unpack m k).symm.surjective y
    exact h f l hy
  have h₁ := hh (‖x‖⁻¹ • x) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne'])
  rwa [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ hp.ne',
    abs_of_pos hp] at h₁

/-- Lemma 3.11 (nri:freezing, nri:fi:shape), collect the four contributions
from moving the metric, moving the chart, the tangent and the normal parts. -/
theorem collect_terms {A H κ τ V D B Q W : ℝ}
    (hh : 10 * A ^ 2 * (1 + κ) ≤ H) (hk : 0 ≤ κ) (ht : 0 ≤ τ) (hv : 0 ≤ V)
    (hd : 0 ≤ D) (hb : 0 ≤ B) (hq : 0 ≤ Q) (hw : 0 ≤ W) :
    1 * (4 * A ^ 2 * κ * τ * V * (B + Q)) +
    (2 * A * (A * (D * V)) +
      (A ^ 2 * V * (D + 2 * (κ * τ) * B) + A ^ 2 * V * (κ * τ * Q + W))) ≤
    H * V * (D + τ * (B + Q) + W) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hv)
    (by positivity))
  rw [show 10 * A ^ 2 * (1 + κ) * V * (D + τ * (B + Q) + W) =
      A ^ 2 * V * (10 * (1 + κ) * (D + τ * (B + Q) + W)) by ring]
  refine le_trans (le_of_eq (b := A ^ 2 * V * (3 * D + 6 * κ * τ * B + 5 * κ * τ * Q + W))
    (by ring)) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith only [hd,hw,show 0 ≤ κ * D by positivity,show 0 ≤ κ * W by positivity,
    show 0 ≤ τ * B by positivity,show 0 ≤ τ * Q by positivity,
    show 0 ≤ κ * τ * B by positivity,show 0 ≤ κ * τ * Q by positivity]

#print axioms dual
#print axioms collect_terms

end DefinableGradient.NormalChart.Freezing
