module

public import DefinableGradient.ExteriorOriginalMetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Lemma 7.4 (lem:exterior-decay), the three bounds on the punctured ball -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace DefinableGradient.Exterior
open Formula Minimum OMinimal NormalChart

variable {n : ℕ+} {R : ℝ} {S : OMinimal} {M Q N : Point n → Mat n} {j : Point n → Point n}
    {V : Set (Point n)}

/-- Lemma 7.4 (lem:exterior-decay), eq:decay-reflection-bound.
Differentiate the two factors u independently. Keep the intermediate
bound in terms of the norm of Du before applying the radial estimate. -/
theorem reflection_derivative {y : Point n} (hy : y ≠ 0)
    (hQ : ∀ᶠ v in 𝓝 y, Q v = 1 - (2 : ℝ) • outer n (direction v) (direction v)) :
    ‖fderiv ℝ Q y‖ ≤ 4 * ‖fderiv ℝ direction y‖ := by
  have hu := (differentials hy _ rfl).2.differentiableAt.hasFDerivAt
  have hp := (((outer n).hasFDerivAt.comp y hu).clm_apply hu).const_smul (2 : ℝ)
  have h := (hp.const_sub 1).congr_of_eventuallyEq (f₁ := Q) hQ
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  let u := direction y
  let v := fderiv ℝ direction y w
  have hd : fderiv ℝ Q y w = -((2 : ℝ) • (outer n u v + outer n v u)) := by
    rw [h.fderiv]
    rfl
  have ho (x z : Point n) : ‖outer n x z‖ = ‖x‖ * ‖z‖ := outer_norm x z
  have hn : ‖u‖ = 1 := direction_norm hy
  rw [hd,norm_neg,norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [ho,ho,hn,one_mul,mul_one]
  have hv : ‖v‖ ≤ ‖fderiv ℝ direction y‖ * ‖w‖ := (fderiv ℝ direction y).le_opNorm w
  linarith

#print axioms reflection_derivative

/-- Lemma 7.4 (lem:exterior-decay), eq:decay-difference, eq:decay-bounds
and eq:decay-reflection-bound. H is M after inversion minus the
identity. Conjugation by the reflection preserves its norm. -/
theorem decay_bounds {L β : ℝ} (hL : 0 < L) (hc : ContDiffOn ℝ 1 M {x | R < ‖x‖})
    (hm : ∀ x, R < ‖x‖ → ‖M x - 1‖ ≤ L * ‖x‖ ^ (-β) ∧
      ‖fderiv ℝ M x‖ ≤ L * ‖x‖ ^ (-1 - β))
    (ho : IsOpen V) (hv : ∀ y ∈ V, y ≠ 0) (hj : MapsTo j V {x | R < ‖x‖})
    (hq : ∀ y ∈ V, j y = ‖y‖ ^ (-2 : ℝ) • y ∧
      Q y = 1 - (2 * ‖y‖ ^ (-2 : ℝ)) • Matrix.vecMulVec y.ofLp y.ofLp)
    (hr : ∀ y ∈ V, Q y = 1 - (2 : ℝ) • outer n (direction y) (direction y))
    (he : ∀ y ∈ V, N y = Q y * M (j y) * Q y) :
    let H := fun y ↦ M (j y) - 1
    ∀ y ∈ V, N y - 1 = Q y * H y * Q y ∧ ‖N y - 1‖ = ‖H y‖ ∧
      ‖H y‖ ≤ L * ‖y‖ ^ β ∧ ‖fderiv ℝ H y‖ ≤ L * ‖y‖ ^ (1 + β) * ‖y‖ ^ (-2 : ℝ) ∧
      L * ‖y‖ ^ (1 + β) * ‖y‖ ^ (-2 : ℝ) = L * ‖y‖ ^ (β - 1) ∧
      ‖fderiv ℝ Q y‖ ≤ 4 * ‖fderiv ℝ direction y‖ ∧
      4 * ‖fderiv ℝ direction y‖ ≤ 4 * ‖y‖⁻¹ := by
  intro H y hy
  have hn := ho.mem_nhds hy
  obtain ⟨hM,hD⟩ := hm _ (hj hy)
  obtain ⟨hd,hN,hH⟩ := exterior_difference (hv y hy) (hq y hy).1 (hq y hy).2 (he y hy) hM
  have hI : j =ᶠ[𝓝 y] inversion := by
    filter_upwards [hn] with x hx
    rw [(hq x hx).1,Real.rpow_neg (norm_nonneg _),Real.rpow_two]
    rfl
  have hE : IsOpen {x : Point n | R < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hDH := composed_bound (hv y hy) hL hI
    ((hc.differentiableOn one_ne_zero).differentiableAt (hE.mem_nhds (hj hy))) hD
  have heq : L * ‖y‖ ^ (1 + β) * ‖y‖ ^ (-2 : ℝ) = L * ‖y‖ ^ (β - 1) := by
    rw [mul_assoc,← Real.rpow_add (norm_pos_iff.mpr (hv y hy)),show 1 + β + -2 = β - 1 by ring]
  exact ⟨hd,hN,hH,hDH.trans_eq heq.symm,heq,
    reflection_derivative (hv y hy) (by filter_upwards [hn] with z hz; exact hr z hz),
    mul_le_mul_of_nonneg_left (radial_bounds (hv y hy) _ (hq y hy).2).2 (by norm_num)⟩

#print axioms decay_bounds

end DefinableGradient.Exterior
