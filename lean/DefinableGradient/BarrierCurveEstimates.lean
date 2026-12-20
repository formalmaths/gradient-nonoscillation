module

public import DefinableGradient.Barrier
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The energy and Young inequalities for the normal motion -/

@[expose] public section
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace DefinableGradient.Barrier
variable {k : ℕ} {r Q K H V w' db dq : ℝ} {n z v : Point k}

/-- Lemma 2.58 (nri:s2:wprime-bound), estimate the normal velocity and
its scalar product with the vertical gradient using the motion inequality. -/
theorem motion_bounds (hmotion : ‖v + z‖ ≤ K * r) :
    ‖v‖ ≤ ‖z‖ + K * r ∧ ⟪z, v⟫ ≤ -‖z‖ ^ 2 + K * r * ‖z‖ := by
  have hv := (norm_sub_le (v + z) z).trans (add_le_add hmotion le_rfl)
  rw [add_sub_cancel_right] at hv
  have hi := (real_inner_le_norm z (v + z)).trans
    (mul_le_mul_of_nonneg_left hmotion (norm_nonneg _))
  rw [inner_add_right,real_inner_self_eq_norm_sq] at hi
  exact ⟨by linarith,by linarith⟩

/-- Lemma 2.58 (nri:s2:wprime-bound). Insert the bound from 2.55 and
Cauchy–Schwarz into the four-term derivative identity. -/
theorem energy_derivative_bound (hr : ‖n‖ = r) (hq : 0 ≤ Q)
    (hmotion : ‖v + z‖ ≤ K * r) (hdb : db ≤ 1 / 4 * ‖z‖ ^ 2 + H * r ^ 2)
    (hdq : dq ≤ V * Q ^ 2)
    (hw : w' = db + ⟪z, v⟫ + dq * r ^ 2 + 2 * Q * ⟪n, v⟫) :
    w' ≤ -(3 / 4) * ‖z‖ ^ 2 + (H + V * Q ^ 2) * r ^ 2 + K * r * ‖z‖ +
      2 * Q * r * (‖z‖ + K * r) := by
  obtain ⟨hv,hi⟩ := motion_bounds hmotion
  have hn := (real_inner_le_norm n v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  rw [hr] at hn
  have hlast := mul_le_mul_of_nonneg_left hn (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hq)
  have hq' := mul_le_mul_of_nonneg_right hdq (sq_nonneg r)
  linarith only [hw,hdb,hi,hq',hlast]

/-- Lemma 2.58 (nri:s2:young-mixed), the two Young estimates and
the squared estimate for the normal velocity. -/
theorem energy_young (hmotion : ‖v + z‖ ≤ K * r) :
    K * r * ‖z‖ ≤ 1 / 4 * ‖z‖ ^ 2 + (K * r) ^ 2 ∧
    2 * Q * r * ‖z‖ ≤ 1 / 4 * ‖z‖ ^ 2 + 4 * (Q * r) ^ 2 ∧
    ‖v‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * (K * r) ^ 2 := by
  have h := (motion_bounds hmotion).1
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  exact ⟨by nlinarith only [sq_nonneg (‖z‖ / 2 - K * r)],
    by nlinarith only [sq_nonneg (‖z‖ / 2 - 2 * Q * r)],
    by nlinarith only [hs,sq_nonneg (‖z‖ - K * r)]⟩

/-- Lemma 2.58 (nri:s2:decrease), with precisely the source constants
L=H+2K²+V+4+2K, 1/8 for the gradient, and 1/16 for the velocity. -/
theorem energy_decrease (hH : 0 ≤ H) (hK : 0 ≤ K) (hQ : 1 ≤ Q)
    (hmotion : ‖v + z‖ ≤ K * r)
    (hw : w' ≤ -(3 / 4) * ‖z‖ ^ 2 + (H + V * Q ^ 2) * r ^ 2 + K * r * ‖z‖ +
      2 * Q * r * (‖z‖ + K * r)) :
    w' ≤ -(1 / 8) * ‖z‖ ^ 2 - 1 / 16 * ‖v‖ ^ 2 +
      (H + 2 * K ^ 2 + V + 4 + 2 * K) * (Q * r) ^ 2 := by
  obtain ⟨h₁,h₂,h₃⟩ := energy_young (Q := Q) hmotion
  have hqq : Q ≤ Q ^ 2 := by nlinarith only [hQ,sq_nonneg (Q - 1)]
  have hcmp : H + V * Q ^ 2 + 9 / 8 * K ^ 2 + 4 * Q ^ 2 + 2 * Q * K ≤
      (H + 2 * K ^ 2 + V + 4 + 2 * K) * Q ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_left (hQ.trans hqq) hH
    have h₂ := mul_le_mul_of_nonneg_left (hQ.trans hqq) (sq_nonneg K)
    have h₃ := mul_le_mul_of_nonneg_left hqq hK
    nlinarith only [h₁,h₂,h₃,sq_nonneg K]
  have hL := mul_le_mul_of_nonneg_right hcmp (sq_nonneg r)
  nlinarith only [hw,h₁,h₂,h₃,hL]

#print axioms motion_bounds
#print axioms energy_derivative_bound
#print axioms energy_young
#print axioms energy_decrease
end DefinableGradient.Barrier
