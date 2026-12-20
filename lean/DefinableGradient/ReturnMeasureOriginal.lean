module

public import DefinableGradient.ReturnMeasureTonelli

/-! # Two derivative bounds on an energy interval -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace DefinableGradient.Return
open Central

/-- Lemma 6.3 (nri:centralmeasure). Two derivative bounds on an energy
interval. Apply the integrated cost inequality with |I| = 1/2 and use
M ≥ 1/256 to absorb the first term, then divide by γ M. -/
theorem central_measure_original : CentralMeasureStatement := by
  intro 𝓢 n N ρ γ α β I J D S h M DE DR B H
  have hI : volume I = ENNReal.ofReal (1/2) := by
    rw [H.radii,Real.volume_Ioo]
    norm_num
  have hB : volume B ≠ ∞ := by
    have hs : B ⊆ I := by rw [H.bad]; exact fun _ hx ↦ hx.1
    exact ne_top_of_le_ne_top (by rw [hI]; exact ENNReal.ofReal_ne_top) (measure_mono hs)
  have hM : 0 ≤ M := le_trans (by norm_num) H.lower
  have hc := total_cost H
  rw [hI] at hc
  have hr := ENNReal.toReal_mono (by finiteness) hc
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hr
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal H.radius.le,
    ENNReal.toReal_ofReal (mul_nonneg H.threshold.le hM),ENNReal.toReal_ofReal hM,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1/2),← div_eq_mul_one_div] at hr
  have ht := central_numerical n N ρ γ M (volume B).toReal H.radius H.threshold H.lower hr
  exact (ENNReal.ofReal_toReal hB).symm.le.trans (ENNReal.ofReal_le_ofReal ht)

#print axioms central_measure_original

end DefinableGradient.Return
