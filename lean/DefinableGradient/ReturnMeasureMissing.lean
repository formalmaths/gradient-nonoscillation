module

public import DefinableGradient.ReturnMeasureFibers

/-! # The cost on each energy fiber missing the simultaneous bounds -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace DefinableGradient.Return.Central

variable {𝓢 : OMinimal} {n N : ℕ+} {ρ γ α β : ℝ} {I J D S h M DE DR B}
  (H : CentralData 𝓢 n N ρ γ α β I J D S h M DE DR B)

include H

/-- Lemma 6.3 (nri:centralmeasure, eq:return-missing). The weight h has
nonnegative Lebesgue integral M over the energy interval. -/
theorem mass : ∫⁻ E in J, ENNReal.ofReal (h E) = ENNReal.ofReal M := by
  have hj : MeasurableSet J := H.energies.symm ▸ measurableSet_Ioo
  rw [H.integral]
  exact (ofReal_integral_eq_lintegral_ofReal H.integrable
    ((ae_restrict_mem hj).mono fun E hE ↦ H.nonneg E hE)).symm

/-- Lemma 6.3 (nri:centralmeasure, eq:return-missing). Removing a finite
set from the energy interval does not change any of the nonnegative integrals. -/
theorem energy_ae {R : ℝ} (hR : R ∈ I) : DE R =ᵐ[volume] J := by
  have hs : DE R ⊆ J := by rw [H.energyFiber R hR]; exact fun _ h ↦ h.1
  exact ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr hs,measure_empty],
    (H.missing R hR).countable.measure_zero _⟩

/-- Lemma 6.3 (nri:centralmeasure, eq:return-missing). Integrate
eq:return-pointwise-cost on the energy fiber. Both summands are
nonnegative and the integral is allowed to be infinite. -/
theorem missing_cost {R : ℝ} (hR : R ∈ B) :
    ENNReal.ofReal (γ * M) ≤ ∫⁻ E in DE R,
      ENNReal.ofReal (energy S R E) + ENNReal.ofReal (h E) * ENNReal.ofReal |radial S R E| := by
  have hi : R ∈ I := by rw [H.bad] at hR; exact hR.1
  rw [ENNReal.ofReal_mul H.threshold.le,← mass H,← setLIntegral_congr (energy_ae H hi),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' (energy_slice H hi).1.measurableSet
  intro E ht
  have hp := ENNReal.ofReal_le_ofReal (pointwise_cost H R hR E ht)
  rw [H.energyFiber R hi] at ht
  have hn := H.nonneg E ht.1
  have hd : 0 < energy S R E := H.increasing _ ht.2
  rw [ENNReal.ofReal_mul H.threshold.le,
    ENNReal.ofReal_add hd.le (mul_nonneg hn (abs_nonneg _)),ENNReal.ofReal_mul hn] at hp
  exact hp

#print axioms mass
#print axioms energy_ae
#print axioms missing_cost

end DefinableGradient.Return.Central
