module

public import DefinableGradient.EscapeOriginalCombined
public import DefinableGradient.EscapeOriginalRational
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Uniform ellipticity and comparison of derivatives -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Escape
open Shear
local notation "act" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)

variable {k l : ℕ} {A : Mat 2} {s : ℝ → ℝ} {d : Point 3 → ℝ} {v : Point 3 → Point 2}
    {M : Point 3 → Mat 3}

/-- Proposition 9.6 (prop:metric), it:ellipticity. Insert the bound
on v in the ellipticity statement of Lemma 9.3. -/
theorem elliptic {Q : ℝ} (hq : 0 ≤ Q) (hm : M = B ∘ v) (hv : ∀ w, ‖v w‖ ≤ Q) :
    let Λ := (1 + Q) ^ 2
    1 ≤ Λ ∧ ∀ w ξ, M w = (M w)ᵀ ∧
      Λ⁻¹ * ‖ξ‖^2 ≤ ⟪ξ, Matrix.toEuclideanLin (M w) ξ⟫ ∧
      ⟪ξ, Matrix.toEuclideanLin (M w) ξ⟫ ≤ Λ * ‖ξ‖^2 := by
  intro Λ
  refine ⟨one_le_pow₀ (le_add_of_nonneg_right hq),?_⟩
  intro w ξ
  have h := shear_original _ _ _ _ shear_equations (v w)
  have hi : (1 + ‖v w‖)^2 ≤ Λ :=
    pow_le_pow_left₀ (by positivity) (add_le_add_right (hv w) 1) 2
  rw [hm,Function.comp_apply]
  refine ⟨h.1.1,?_ ,(h.2.1 ξ).2.trans (mul_le_mul_of_nonneg_right hi (sq_nonneg _))⟩
  apply le_trans _ (h.2.1 ξ).1
  rw [inv_pow]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hi) (sq_nonneg _)

#print axioms elliptic

/-- Proposition 9.6 (prop:metric), eq:escape-transfer. Use Lemma
9.3 at v and zero, then along w + rz with r positive. Take both
limits before passing to the operator norm. -/
theorem transfer {Q : ℝ} (hq : 0 ≤ Q) (hm : M = B ∘ v) (hv : ∀ w, ‖v w‖ ≤ Q)
    (hM : AnalyticOnNhd ℝ M univ) (hd : Differentiable ℝ v) (w : Point 3) :
    ‖M w - 1‖ ≤ (1 + Q) * ‖v w‖ ∧ ‖fderiv ℝ v w‖ ≤ ‖fderiv ℝ M w‖ ∧
      ‖fderiv ℝ M w‖ ≤ (1 + 2 * Q) * ‖fderiv ℝ v w‖ := by
  have hb : B 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hdiff (z) : ‖v z - v w‖ ≤ ‖M z - M w‖ ∧
      ‖M z - M w‖ ≤ (1 + 2 * Q) * ‖v z - v w‖ := by
    rw [hm,Function.comp_apply,Function.comp_apply]
    obtain ⟨hl,hu⟩ := (shear_original _ _ _ _ shear_equations (v z)).2.2.1 (v w)
    exact ⟨hl,hu.trans (mul_le_mul_of_nonneg_right (by linarith [hv z,hv w]) (norm_nonneg _))⟩
  have ht (z) := ((hd w).hasFDerivAt.hasLineDerivAt z).tendsto_slope_zero_right.norm
  have ht' (z) :=
    ((hM w (mem_univ _)).differentiableAt.hasFDerivAt.hasLineDerivAt z)
      |>.tendsto_slope_zero_right.norm
  refine ⟨?_,?_,?_⟩
  · have h := (shear_original _ _ _ _ shear_equations (v w)).2.2.1 0 |>.2
    rw [sub_zero,norm_zero,add_zero,hb] at h
    rw [hm,Function.comp_apply]
    exact h.trans (mul_le_mul_of_nonneg_right (add_le_add_right (hv w) 1) (norm_nonneg _))
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    refine le_trans ?_ ((fderiv ℝ M w).le_opNorm z)
    apply le_of_tendsto_of_tendsto (ht z) (ht' z)
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [norm_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (hdiff _).1 (norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((fderiv ℝ v w).le_opNorm z) (by positivity))
  apply le_of_tendsto_of_tendsto (ht' z) ((ht z).const_mul _)
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [norm_smul,norm_smul,mul_left_comm (1 + 2 * Q)]
  exact mul_le_mul_of_nonneg_left (hdiff _).2 (norm_nonneg _)

#print axioms transfer

/-- Proposition 9.6 (prop:metric), eq:escape-rates. Use the single
constant L = (1 + 2K)(2k + 2)K for the two rates. -/
theorem rates {m : ℝ} (k : ℕ) {Q : ℝ} (hq : 0 < Q)
    (hb : ∀ w, 1 ≤ ‖w‖ → ‖v w‖ ≤ Q * ‖w‖ ^ (-m) ∧
      ‖fderiv ℝ v w‖ ≤ (2 * (k : ℝ) + 2) * Q * ‖w‖⁻¹)
    (ht : ∀ w, ‖M w - 1‖ ≤ (1 + Q) * ‖v w‖ ∧ ‖fderiv ℝ v w‖ ≤ ‖fderiv ℝ M w‖ ∧
      ‖fderiv ℝ M w‖ ≤ (1 + 2 * Q) * ‖fderiv ℝ v w‖) :
    ∃ L > (0 : ℝ), ∀ w, 1 ≤ ‖w‖ →
      ‖M w - 1‖ ≤ L * ‖w‖ ^ (-m) ∧ ‖fderiv ℝ M w‖ ≤ L * ‖w‖⁻¹ := by
  refine ⟨(1+2*Q)*(2*(k:ℝ)+2)*Q,by positivity,?_⟩
  intro w hw
  obtain ⟨h₁,h₂⟩ := hb _ hw
  obtain ⟨h₃,_,h₄⟩ := ht w
  constructor
  · refine (h₃.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) hq.le) (by positivity)
  exact (h₄.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans_eq (by ring)

#print axioms rates

end DefinableGradient.Examples.Escape
