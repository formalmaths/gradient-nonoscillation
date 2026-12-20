module

public import DefinableGradient.SmoothOriginalData
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! # Alternating signs and the two infima -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Smooth
open Real Polynomial
open scoped ContDiff

variable {h c b : ℝ → ℝ}
  (data : ∀ x : ℝ, x ≠ 0 → h x = exp (-(x ^ 2)⁻¹) * sin x⁻¹ ∧
    c x = x⁻¹ * h x ∧ b x = deriv h x - c x)

include data

/-- Proposition 9.1 (prop:smooth-crossings, eq:flat-sign). Evaluate at
the reciprocal of a positive integral multiple of π. -/
theorem sample_sign (j : ℕ) (hj : 0 < j) :
    h ((j : ℝ) * π)⁻¹ = 0 ∧ c ((j : ℝ) * π)⁻¹ = 0 ∧
    b ((j : ℝ) * π)⁻¹ = (-1) ^ (j + 1) * (j * π) ^ 2 * exp (-((j * π) ^ 2)) := by
  have hx : ((j : ℝ) * π)⁻¹ ≠ 0 := (inv_pos.mpr (mul_pos (by positivity) pi_pos)).ne'
  obtain ⟨ha, hd, _⟩ := data _ hx
  rw [coeff data hx, hd, ha, inv_inv, sin_nat_mul_pi, cos_nat_mul_pi, inv_pow, inv_inv]
  simp only [mul_zero, zero_sub, pow_succ, true_and]
  ring

/-- Proposition 9.1 (prop:smooth-crossings).
The odd and even samples give the two zero infima. -/
theorem infima {δ : ℝ} (hd : 0 < δ) :
    let A := {x ∈ Ioo 0 δ | 0 < b x}
    IsGLB A 0 ∧ IsGLB (Ioo 0 δ \ A) 0 := by
  intro A
  have hr : Tendsto (fun j : ℕ ↦ ((j : ℝ) * π)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const pi_pos)
  have ha (i : ℕ) : Tendsto (fun j : ℕ ↦ 2 * j + i) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun j ↦ by simp only [id_eq]; omega) tendsto_id
  have he (S : Set ℝ) (hs : S ⊆ Ioo 0 δ) (i : ℕ)
      (h : ∀ j : ℕ, 0 < j → let x := (((2 * j + i : ℕ) : ℝ) * π)⁻¹
        x ∈ Ioo 0 δ → x ∈ S) : IsGLB S 0 := by
    have ht := hr.comp (ha i)
    refine isGLB_of_mem_closure (fun _ hx ↦ (hs hx).1.le) ?_
    apply mem_closure_of_tendsto (ht.mono_right nhdsWithin_le_nhds)
    filter_upwards [eventually_gt_atTop 0, ht.eventually (Ioo_mem_nhdsGT hd)] with j hj hx
    exact h j hj hx
  constructor
  · refine he _ (fun _ hx ↦ hx.1) 1 ?_
    intro j hj x hx
    refine ⟨hx, ?_⟩
    unfold x
    rw [(sample_sign data _ (by omega : 0 < 2 * j + 1)).2.2,
      pow_succ, pow_succ, pow_mul]
    norm_num
    positivity
  · refine he _ sdiff_subset 0 ?_
    intro j hj x hx
    refine ⟨hx, fun h ↦ ?_⟩
    have hp := h.2
    unfold x at hp
    rw [(sample_sign data _ (by omega : 0 < 2 * j + 0)).2.2,
      Nat.add_zero, pow_succ, pow_mul] at hp
    norm_num at hp
    exact (not_lt_of_ge (by positivity)) hp

#print axioms sample_sign
#print axioms infima

end DefinableGradient.Examples.Smooth
