module

public import DefinableGradient.SmoothOriginalGradient
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The clock and the simple zeros -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Smooth
open Real Polynomial
open scoped ContDiff

variable {θ : ℝ → Point 2} {h : ℝ → ℝ}
  (hθ : ∀ t, θ t = pair (exp (-t)) (h (exp (-t)))) (hc : ContDiff ℝ ∞ h)
include hθ hc

/-- Proposition 9.1(iii)–(v) (prop:smooth-crossings).
The smooth graph, convergence, and the two component derivatives. -/
theorem path (h0 : h 0 = 0) :
    ContDiff ℝ ∞ θ ∧ Tendsto θ atTop (𝓝 0) ∧
    ∀ t, let x := exp (-t)
      HasDerivAt θ (pair (-x) (-x * deriv h x)) t ∧
      HasDerivAt (fun r ↦ θ r 1) (-x * deriv h x) t := by
  let p := fun x ↦ pair x (h x)
  have hp : ContDiff ℝ ∞ p := by
    apply contDiff_euclidean.mpr
    intro i
    fin_cases i
    · exact contDiff_id
    · exact hc
  have hz : p 0 = 0 := by
    ext i
    fin_cases i <;> simp [p, pair, h0]
  have he : θ = p ∘ fun t ↦ exp (-t) := funext hθ
  refine ⟨he.symm ▸ hp.comp contDiff_id.neg.exp, ?_, ?_⟩
  · simpa only [he, hz] using
      (hp.continuous.tendsto 0).comp tendsto_exp_neg_atTop_nhds_zero
  intro t x
  have hx : HasDerivAt (fun r ↦ exp (-r)) (-x) t := by
    simpa [x] using (hasDerivAt_id' t).neg.exp
  have hy : HasDerivAt (fun r ↦ θ r 1) (-x * deriv h x) t := by
    rw [mul_comm, he]
    exact ((hc.differentiable (by simp) x).hasDerivAt.comp t hx)
  refine ⟨?_, hy⟩
  have hd : HasDerivAt (fun r ↦ (θ r).ofLp) (pair (-x) (-x * deriv h x)).ofLp t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · rw [he]
      exact hx
    · exact hy
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt t hd

/-- Proposition 9.1(vi) (prop:smooth-crossings).
At τⱼ = log(jπ) the scalar derivative has the asserted nonzero value. -/
theorem crossings {b c : ℝ → ℝ} (h0 : h 0 = 0)
    (data : ∀ x : ℝ, x ≠ 0 → h x = exp (-(x ^ 2)⁻¹) * sin x⁻¹ ∧
      c x = x⁻¹ * h x ∧ b x = deriv h x - c x) (T : ℝ) :
    ∃ t > T, θ t 1 = 0 ∧ deriv (fun r ↦ θ r 1) t ≠ 0 := by
  have ht : Tendsto (fun j : ℕ ↦ log (j * π)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const pi_pos)
  obtain ⟨j, hj, hT⟩ := ((eventually_gt_atTop 0).and (ht.eventually (eventually_gt_atTop T))).exists
  have hjπ : 0 < (j : ℝ) * π := mul_pos (by positivity) pi_pos
  let τ := log (j * π)
  have he : exp (-τ) = (j * π)⁻¹ := by rw [exp_neg, exp_log hjπ]
  obtain ⟨ha, hc', hb⟩ := sample_sign data j hj
  have hx := (data _ (inv_pos.mpr hjπ).ne').2.2
  rw [hc', sub_zero] at hx
  have hd : deriv (fun r ↦ θ r 1) τ = (-1) ^ j * (j * π) * exp (-((j * π) ^ 2)) := by
    rw [((path hθ hc h0).2.2 τ).2.deriv, he, ← hx, hb, pow_succ]
    field_simp
  refine ⟨τ, hT, ?_, hd.trans_ne ?_⟩
  · rw [hθ, he, ha]
    rfl
  · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hjπ.ne') (exp_pos _).ne'

#print axioms path
#print axioms crossings

end DefinableGradient.Examples.Smooth
