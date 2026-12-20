module

public import DefinableGradient.FootFixedWidth

/-! # Bound on the radial quotient error -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:ratio), quantitative
control of the two terms after the quotient rule. -/
theorem ratio_error {m k : ℕ} {a b R T t : ℝ} {p : Point m →L[ℝ] ℝ}
    {D : Point k →L[ℝ] Point m} {e : Point k}
    (ha : 0 < a) (hb : 0 < b) (hR : R ∈ Icc 0 T) (he : ‖e‖ = 1)
    (ht : t ≤ 1 / 2) (hs : |1 - a * b⁻¹| ≤ 2 * t)
    (hp : ‖p‖ ≤ t) (hd : a⁻¹ * ‖D‖ ≤ 1) :
    |a * b⁻¹ - a * R * (b ^ 2)⁻¹ * p (D e) - 1| ≤ (2 + 4 * T) * t := by
  have ht₀ := (norm_nonneg _).trans hp
  have hr := hR.1
  have hT := hr.trans hR.2
  have h₁ : (a * b⁻¹) ^ 2 ≤ 4 := by
    have h : a * b⁻¹ ≤ 2 := by linarith [(abs_le.mp hs).1]
    nlinarith only [h,show 0 ≤ a * b⁻¹ by positivity]
  have h₂ : |p (D e)| ≤ t * a := by
    rw [inv_mul_le_iff₀ ha,mul_one] at hd
    rw [← Real.norm_eq_abs]
    exact (p.le_opNorm _).trans (mul_le_mul hp (Freezing.unit_apply hd he.le)
      (norm_nonneg _) ht₀)
  rw [sub_right_comm]
  rw [add_mul]
  refine (abs_sub _ _).trans (add_le_add (by rwa [abs_sub_comm]) ?_)
  · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ a * R * (b ^ 2)⁻¹)]
    calc
      _ ≤ a * R * (b ^ 2)⁻¹ * (t * a) := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = (a * b⁻¹) ^ 2 * R * t := by ring
      _ ≤ 4 * T * t := by gcongr; exact hR.2

#print axioms ratio_error

end DefinableGradient.NormalChart.Foot
