module

public import DefinableGradient.ReturnMeasureMissing
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Extend the radial integrand by zero off the open set -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace DefinableGradient.Return.Central

variable {𝓢 : OMinimal} {n N : ℕ+} {ρ γ α β : ℝ} {I J D S h M DE DR B}
  (H : CentralData 𝓢 n N ρ γ α β I J D S h M DE DR B)

include H

/-- Lemma 6.3 (nri:centralmeasure, eq:return-missing). Use the absolute
radial derivative on the given open domain and zero outside that domain. -/
def radial_cost (D : Set (ℝ × ℝ)) (S : ℝ × ℝ → ℝ) :=
  D.indicator (fun z ↦ ENNReal.ofReal |radial S z.1 z.2|)

/-- Lemma 6.3 (nri:centralmeasure, eq:return-missing). Continuity of
the differential on D gives measurability of the radial integrand. -/
theorem radial_measurable : Measurable (radial_cost D S) := by
  classical
  have hc : ContinuousOn (fun z : ℝ × ℝ ↦ radial S z.1 z.2) D := by
    apply ((H.regular.continuousOn_fderiv_of_isOpen H.openD le_rfl).clm_apply
      (continuousOn_const (c := (1,0)))).congr
    intro z hz
    have hd := (H.regular.contDiffAt (H.openD.mem_nhds hz)).differentiableAt one_ne_zero
    exact (hd.hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv
  have h : ContinuousOn (fun z ↦ ENNReal.ofReal |radial S z.1 z.2|) D :=
    ENNReal.continuous_ofReal.comp_continuousOn hc.abs
  exact h.measurable_piecewise continuous_zero.continuousOn H.openD.measurableSet

/-- Lemma 6.3 (nri:centralmeasure, eq:return-missing). Split the cost
on a bad fiber into its two summands. The first area bound controls the
first summand and the zero extension expresses the second over J. -/
theorem fiber_cost {R : ℝ} (hR : R ∈ B) :
    ENNReal.ofReal (γ * M) ≤ n.val * ENNReal.ofReal ρ +
      ∫⁻ E in J, ENNReal.ofReal (h E) * radial_cost D S (R,E) := by
  have hi : R ∈ I := by rw [H.bad] at hR; exact hR.1
  obtain ⟨ho,hf⟩ := energy_slice H hi
  have he : ContinuousOn (energy S R) (DE R) := hf.continuousOn_deriv_of_isOpen ho le_rfl
  have hc := missing_cost H hR
  have hm : AEMeasurable (fun E ↦ ENNReal.ofReal (energy S R E)) (volume.restrict (DE R)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn he).aemeasurable ho.measurableSet
  rw [lintegral_add_left' hm] at hc
  refine hc.trans (add_le_add (energy_area H hi) (le_of_eq ?_))
  rw [← setLIntegral_congr (energy_ae H hi)]
  apply setLIntegral_congr_fun ho.measurableSet
  intro E ht
  rw [H.energyFiber R hi] at ht
  simp only [radial_cost,indicator_of_mem ht.2]

#print axioms radial_cost
#print axioms radial_measurable
#print axioms fiber_cost

end DefinableGradient.Return.Central
