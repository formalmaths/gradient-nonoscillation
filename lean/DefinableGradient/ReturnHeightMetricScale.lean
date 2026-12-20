module

public import DefinableGradient.ReturnHeightMetricDual

/-! # The scaled dual norm estimate -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Height
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands InnerProductSpace

/-- Lemma 6.6 (nri:height, eq:height-metric). Divide by the label
derivative, use v ≤ 1 twice, and substitute the radial test and the
selection bound. -/
theorem scale_bound {a v r t h x d B y τ : ℝ}
    (hτ : 0 < τ) (ha : 0 < a) (hv : v ∈ radialRange) (ht : 0 < t) (hh : 0 ≤ h)
    (hx : 0 ≤ x) (hd : 0 ≤ d) (hr : 4 * |r| ≤ τ * t) (hf : x / t ≤ B + y) :
    v * a * (h * (x + v * a⁻¹ * |r| * d) + a⁻¹ * |r|) / t ≤
      τ / 4 + h * (τ / 4 * d + a * y) + h * a * B := by
  have hv₀ : 0 ≤ v := (by norm_num : (0 : ℝ) ≤ 3/5).trans hv.1
  have hv₁ : v ≤ 1 := hv.2.trans (by norm_num)
  have hr' : |r| / t ≤ τ / 4 := (div_le_iff₀ ht).mpr (by linarith only [hr])
  have hr'' : v * (|r| / t) ≤ τ / 4 := by
    exact (mul_le_mul_of_nonneg_left hr' hv₀).trans (mul_le_of_le_one_left (by positivity) hv₁)
  calc
    _ = v * (h * (a * (x / t) + v * (|r| / t) * d) + |r| / t) := by
      field_simp
    _ ≤ h * (a * (x / t) + v * (|r| / t) * d) + |r| / t :=
      mul_le_of_le_one_left (by positivity) hv₁
    _ ≤ h * (a * (B + y) + τ / 4 * d) + τ / 4 :=
      add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hf ha.le)
          (mul_le_mul_of_nonneg_right hr'' hd)) hh) hr'
    _ = _ := by ring

#print axioms scale_bound

end DefinableGradient.Return.Height
