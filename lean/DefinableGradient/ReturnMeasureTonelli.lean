module

public import DefinableGradient.ReturnMeasureCost
public import DefinableGradient.ReturnMeasureBad

/-! # Tonelli's theorem for the radial cost -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace DefinableGradient.Return.Central

variable {𝓢 : OMinimal} {n N : ℕ+} {ρ γ α β : ℝ} {I J D S h M DE DR B}
  (H : CentralData 𝓢 n N ρ γ α β I J D S h M DE DR B)

include H

/-- Lemma 6.3 (nri:centralmeasure, eq:return-missing). Restricting the
zero-extended radial derivative to the bad radii costs at most the
second area bound at each fixed energy. -/
theorem radial_bound {E : ℝ} (hE : E ∈ J) :
    ∫⁻ R in B, radial_cost D S (R,E) ≤ N.val * ENNReal.ofReal ρ := by
  let V := {R | (R,E) ∈ D}
  have hv : MeasurableSet V :=
    (H.openD.preimage (continuous_id.prodMk continuous_const)).measurableSet
  have he : (fun R ↦ radial_cost D S (R,E)) =
      V.indicator (fun R ↦ ENNReal.ofReal |radial S R E|) := by
    funext R
    by_cases h : (R,E) ∈ D <;> simp [V,radial_cost,h]
  rw [he,setLIntegral_indicator hv]
  refine (lintegral_mono_set ?_).trans (radial_area H hE)
  rw [H.radialFiber E hE]
  exact fun _ hx ↦ ⟨(H.domain hx.1).1,hx.1⟩

/-- Lemma 6.3 (nri:centralmeasure). Tonelli interchanges radius and
energy for the weighted radial derivative. Use the second area bound
inside the energy integral and then the identity defining M. -/
theorem tonelli :
    ∫⁻ R in B, ∫⁻ E in J, ENNReal.ofReal (h E) * radial_cost D S (R,E) ≤
      N.val * ENNReal.ofReal ρ * ENNReal.ofReal M := by
  have hj : MeasurableSet J := H.energies.symm ▸ measurableSet_Ioo
  let K := fun R E ↦ ENNReal.ofReal (h E) * radial_cost D S (R,E)
  have hm : AEMeasurable (Function.uncurry K) ((volume.restrict B).prod (volume.restrict J)) :=
    H.integrable.aemeasurable.ennreal_ofReal.comp_snd.mul (radial_measurable H).aemeasurable
  rw [lintegral_lintegral_swap (f := K) hm,mul_comm _ (ENNReal.ofReal M),← mass H,
    ← lintegral_mul_const' _ _ (by finiteness)]
  apply setLIntegral_mono' hj
  intro E hE
  unfold K
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (radial_bound H hE) _

/-- Lemma 6.3 (nri:centralmeasure). Integrate eq:return-missing over B,
bound its length by the length of the ambient radius interval in the
first summand, and use Tonelli for the other. -/
theorem total_cost :
    ENNReal.ofReal (γ * M) * volume B ≤
      n.val * ENNReal.ofReal ρ * volume I + N.val * ENNReal.ofReal ρ * ENNReal.ofReal M := by
  have hs : B ⊆ I := by rw [H.bad]; exact fun _ hx ↦ hx.1
  have hc := setLIntegral_mono' (μ := volume) (f := fun _ ↦ ENNReal.ofReal (γ * M))
    (g := fun R ↦ n.val * ENNReal.ofReal ρ +
      ∫⁻ E in J, ENNReal.ofReal (h E) * radial_cost D S (R,E))
    (bad_measurable H) (fun _ hR ↦ fiber_cost H hR)
  rw [setLIntegral_const,lintegral_add_left measurable_const,setLIntegral_const] at hc
  exact hc.trans (add_le_add (mul_le_mul_right (measure_mono hs) _) (tonelli H))

#print axioms radial_bound
#print axioms tonelli
#print axioms total_cost

end DefinableGradient.Return.Central
