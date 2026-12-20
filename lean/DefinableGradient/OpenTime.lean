module

public import DefinableGradient.OpenDomains
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Positive time change for Lemma 7.1 (lem:open-limit)

The clock integrates the positive continuous factor on the original time interval.
The inverse is used only on the image of the open tail.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace DefinableGradient
namespace OpenTime

/-- Lemma 7.1 (lem:open-limit), the clock and its inverse on the open tail. -/
theorem clock {J : Set ℝ} {a : ℝ} (ha : a ∈ J) (ho : IsOpen J) (hj : J.OrdConnected)
    {f : ℝ → ℝ} (hf : ContinuousOn f J) (hp : ∀ t ∈ J, 0 < f t) :
    let I := J ∩ Ioi a
    ∃ τ σ : ℝ → ℝ,
      let K := τ '' I
      I.Nonempty ∧ K.Nonempty ∧ IsOpen K ∧ Convex ℝ K ∧ StrictMonoOn τ I ∧
      ContDiffOn ℝ 1 τ I ∧ (∀ t ∈ I, HasDerivAt τ (f t) t) ∧
      ContDiffOn ℝ 1 σ K ∧
      ∀ t ∈ I, σ (τ t) = t ∧ HasDerivAt σ (f t)⁻¹ (τ t) := by
  let I := J ∩ Ioi a
  have hi : IsOpen I := ho.inter isOpen_Ioi
  have hio : I.OrdConnected := hj.inter ordConnected_Ioi
  have hin : I.Nonempty :=
    Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ha))
      (self_mem_nhdsWithin (s := Ioi a)))
  let τ := fun t : ℝ ↦ ∫ u in a..t, f u
  have hd : ∀ t ∈ I, HasDerivAt τ (f t) t := by
    intro t ht
    exact intervalIntegral.integral_hasDerivAt_right
      (hf.mono (hj.uIcc_subset ha ht.1)).intervalIntegrable
      (hf.stronglyMeasurableAtFilter ho t ht.1) (hf.continuousAt (ho.mem_nhds ht.1))
  have hτ : ContDiffOn ℝ 1 τ I := by
    refine (contDiffOn_one_iff_derivWithin hi.uniqueDiffOn).mpr
      ⟨fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt, ?_⟩
    exact (hf.mono inter_subset_left).congr fun t ht ↦
      (hd t ht).hasDerivWithinAt.derivWithin (hi.uniqueDiffOn t ht)
  have hinc : StrictMonoOn τ I := by
    apply strictMonoOn_of_deriv_pos (convex_iff_ordConnected.mpr hio) hτ.continuousOn
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact hp t (interior_subset ht).1
  let K := τ '' I
  have hko : K.OrdConnected := isPreconnected_iff_ordConnected.mp
    ((isPreconnected_iff_ordConnected.mpr hio).image τ hτ.continuousOn)
  have hk : IsOpen K := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨u, hu, hut⟩ : (I ∩ Iio t).Nonempty :=
      Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (hi.mem_nhds ht))
        (self_mem_nhdsWithin (s := Iio t)))
    obtain ⟨v, hv, htv⟩ : (I ∩ Ioi t).Nonempty :=
      Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (hi.mem_nhds ht))
        (self_mem_nhdsWithin (s := Ioi t)))
    exact mem_of_superset (Ioo_mem_nhds (hinc hu ht hut) (hinc ht hv htv))
      (Ioo_subset_Icc_self.trans (hko.out (mem_image_of_mem τ hu) (mem_image_of_mem τ hv)))
  let σ := Function.invFunOn τ I
  have hl : LeftInvOn σ τ I := hinc.injOn.leftInvOn_invFunOn
  have hs : StrictMonoOn σ K := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨u, hu, rfl⟩ htu
    rw [hl ht, hl hu]
    exact (hinc.lt_iff_lt ht hu).mp htu
  have hm : MapsTo σ K I := by
    rintro _ ⟨t, ht, rfl⟩
    rwa [hl ht]
  have hc : ∀ u ∈ K, ContinuousAt σ u := by
    intro u hu
    apply hs.continuousAt_of_image_mem_nhds (hk.mem_nhds hu)
    change σ '' τ '' I ∈ 𝓝 (σ u)
    rw [hl.image_image]
    exact hi.mem_nhds (hm hu)
  have hsd : ∀ u ∈ K, HasDerivAt σ (f (σ u))⁻¹ u := by
    intro u hu
    apply HasDerivAt.of_local_left_inverse (hc u hu) (hd _ (hm hu)) (hp _ (hm hu).1).ne'
    filter_upwards [hk.mem_nhds hu] with v hv
    obtain ⟨t, ht, rfl⟩ := hv
    rw [hl ht]
  have hσ : ContDiffOn ℝ 1 σ K := by
    refine (contDiffOn_one_iff_derivWithin hk.uniqueDiffOn).mpr
      ⟨fun u hu ↦ (hsd u hu).differentiableAt.differentiableWithinAt, ?_⟩
    have hsc : ContinuousOn σ K := fun u hu ↦ (hc u hu).continuousWithinAt
    have hcf := (hf.comp hsc (hm.mono_right inter_subset_left)).inv₀
      (fun u hu ↦ (hp _ (hm hu).1).ne')
    exact hcf.congr fun u hu ↦ (hsd u hu).hasDerivWithinAt.derivWithin (hk.uniqueDiffOn u hu)
  refine ⟨τ, σ, hin, hin.image τ, hk, convex_iff_ordConnected.mpr hko, hinc, hτ, hd, hσ, ?_⟩
  intro t ht
  exact ⟨hl ht, by simpa only [hl ht] using hsd _ (mem_image_of_mem τ ht)⟩

#print axioms clock

end OpenTime
end DefinableGradient
