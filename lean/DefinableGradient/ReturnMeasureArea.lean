module

public import DefinableGradient.ReturnMeasureImages

/-! # The one-dimensional area bound with a multiplicity -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace DefinableGradient.Return.Central

/-- Lemma 6.3 (nri:centralmeasure, eq:return-multiplicities). The
one-dimensional area formula with at most n noncritical preimages per
value. The critical set gives no contribution. On each injective piece,
the change of variables formula gives the length of its image. -/
theorem area_formula {U T : Set ℝ} {f : ℝ → ℝ} {n : ℕ} (ho : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hr : MapsTo f U T)
    (hc : ∀ s ∈ T, {x ∈ U | f x = s ∧ deriv f x ≠ 0}.encard ≤ n) :
    ∫⁻ x in U, ENNReal.ofReal |deriv f x| ≤ n * volume T := by
  classical
  let V := {x ∈ U | deriv f x ≠ 0}
  let g := fun x ↦ ENNReal.ofReal |deriv f x|
  obtain ⟨A,hA,hd,hi⟩ := area_pieces ho hf
  have ha (i) : A i ⊆ V := (subset_iUnion A i).trans hA.subset
  have hu (i) : A i ⊆ U := fun _ hx ↦ (ha i hx).1
  have hm (i) : MeasurableSet (f '' A i) :=
    (hi i).1.image_of_continuousOn_injOn (hf.continuousOn.mono (hu i)) (hi i).2
  have hp (i) : ∫⁻ x in A i, g x = volume (f '' A i) := by
    have hd' (x) (hx : x ∈ A i) : HasDerivWithinAt f (deriv f x) (A i) x :=
      ((hf.contDiffAt (ho.mem_nhds (hu i hx))).differentiableAt
        one_ne_zero).hasDerivAt.hasDerivWithinAt
    simpa only [g,mul_one,setLIntegral_const,one_mul] using
      (lintegral_image_eq_lintegral_abs_deriv_mul (hi i).1 hd' (hi i).2 (fun _ ↦ 1)).symm
  have he : U.indicator g = (⋃ i, A i).indicator g := by
    rw [hA]
    funext x
    by_cases hx : deriv f x = 0
    · simp [indicator_apply,g,hx]
    simp [indicator_apply,hx]
  calc
    ∫⁻ x in U, g x = ∫⁻ x in ⋃ i, A i, g x := by
      rw [← lintegral_indicator ho.measurableSet,he,
        lintegral_indicator (MeasurableSet.iUnion (fun i ↦ (hi i).1))]
    _ = ∑' i, volume (f '' A i) := by
      rw [lintegral_iUnion (fun i ↦ (hi i).1) hd]
      exact tsum_congr hp
    _ ≤ _ := by
      refine image_mass hd ha hm (hr.mono_left (fun _ hx ↦ hx.1)) fun s hs ↦ ?_
      refine le_trans (Set.encard_mono ?_) (hc s hs)
      exact fun x hx ↦ ⟨hx.1.1,hx.2,hx.1.2⟩

#print axioms area_formula

end DefinableGradient.Return.Central
