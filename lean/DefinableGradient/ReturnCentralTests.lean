module

public import DefinableGradient.ReturnCentralImplicit

/-! # Uniform bounds at the central tests -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Central
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open WithLp
variable {m k : ℕ} {P D : Set (Point m × ℝ)} {ρ γ : ℝ}
  {H χ : (Point m × ℝ) × ℝ → ℝ} {e μ : Point m × ℝ → ℝ}
  {E : Set (Point m)} {a : Point m → ℝ} {σ : Point m × ℝ → Point k}
local notation "A₀" => rootDomain P D ρ H e
local notation "T₀" => (Ioo (0 : ℝ) ρ)
variable {y : Point m} {R v : ℝ}
local notation "z₀" => ((y, R), v)
local notation "s₀" => χ ((y, R), v)
local notation "λ₀" => deriv (fun t ↦ H ((y, R), t)) (χ ((y, R), v))
local notation "π₀" => deriv (fun r ↦ H ((y, r), χ ((y, R), v))) R
local notation "D₀" => (fun x ↦ χ ((x, R), v))
local notation "G₁" => testDomain a μ γ (rootDomain P D ρ H e) H χ

/-- Lemma 6.4 (nri:central, eq:central-transverse). Divide the two
implicit identities by the positive slope and apply both smallness
tests and the disk label bound. -/
theorem partial_bounds (hP : IsOpen P) (hD : IsOpen D) (hs : D ⊆ E ×ˢ Ioo 0 1)
    (he : ContDiffOn ℝ 2 e (E ×ˢ Ioo 0 1))
    (hH : ContDiffOn ℝ 2 H (P ×ˢ T₀))
    (ho : IsOpen A₀) (hc : ContDiffOn ℝ 2 χ A₀) (ht : MapsTo χ A₀ T₀)
    (hr : ∀ z ∈ A₀, ∀ s ∈ T₀, H (z.1, s) = e (z.1.1, z.2) ↔ s = χ z)
    (hp : ∀ p ∈ P, ∀ s ∈ T₀, 0 < deriv (fun t ↦ H (p, t)) s)
    (hlabel : ∀ y v, (y, v) ∈ D →
      ‖deriv (fun r ↦ σ (y, r)) v‖ ≤ 2 * (k : ℝ) ∧
      0 < deriv (fun r ↦ e (y, r)) v ∧
      deriv (fun r ↦ e (y, r)) v ≤ (1 + 2 * (k : ℝ)) * a y * μ (y, v))
    (hz : z₀ ∈ G₁) :
    |deriv (fun r ↦ χ ((y, r), v)) R| ≤ γ ∧
      |deriv (fun t ↦ χ ((y, R), t)) v| ≤ (1 + 2 * (k : ℝ)) * γ := by
  have hlam : 0 < λ₀ := hp (y, R) hz.1.1 s₀ (ht hz.1)
  obtain ⟨hc₁, hc₂, _⟩ := root_partials hP hD hs he hH ho hc ht hr hz.1
  have hh : max (a y * μ (y, v)) |π₀| ≤ γ * λ₀ := hz.2
  obtain ⟨_, he₁, he₂⟩ := hlabel _ _ hz.1.2.1
  constructor
  · apply le_of_mul_le_mul_left _ hlam
    rw [← abs_of_pos hlam, ← abs_mul, hc₁, abs_neg, abs_of_pos hlam, mul_comm]
    exact (max_le_iff.mp hh).2
  · apply le_of_mul_le_mul_left _ hlam
    rw [← abs_of_pos hlam, ← abs_mul, hc₂, abs_of_pos he₁, abs_of_pos hlam]
    refine he₂.trans ?_
    rw [mul_assoc, mul_left_comm λ₀, mul_comm λ₀]
    exact mul_le_mul_of_nonneg_left (max_le_iff.mp hh).1 (by positivity)

/-- Lemma 6.4 (nri:central, eq:central-exception).
Bound the two transverse coordinates by the fixed intervals. -/
theorem plane_bound {w : Point 2} (hr : w 0 ∈ Ioo (-2 : ℝ) 2)
    (hv : w 1 ∈ Ioo (0 : ℝ) 1) : ‖w‖ ≤ 3 := by
  have h₀ := pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr hr).le 2
  have h₁ := pow_le_pow_left₀ hv.1.le hv.2.le 2
  rw [sq_abs] at h₀
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  linarith only [h₀, h₁]

#print axioms partial_bounds
#print axioms plane_bound

end DefinableGradient.Return.Central
