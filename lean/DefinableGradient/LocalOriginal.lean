module

public import DefinableGradient.IncidenceOriginal
import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Continuous extension to the oriented endpoint in Corollary 1.2 -/

@[expose] public section
noncomputable section
open Set Filter Topology

namespace DefinableGradient

/-- Corollary 1.2 (cor:locally-definable).
Extend the oriented trajectory continuously to the compact interval
from zs to sup(zJ) in the extended real line. When the terminal time
belongs to the given interval, continuity forces the same endpoint value.
The closure of the trajectory image lies in the compact extended image. -/
theorem local_image_closure_original {n : ℕ+} {I : Set ℝ} {s z : ℝ}
    {U : Set (Point n)} {θ : ℝ → Point n} {a : Point n} (ha : a ∈ U)
    (hi : Convex ℝ I) (hs : s ∈ interior I) (hz : IsSign z)
    (hc : ContinuousOn θ I) (hu : MapsTo θ I U)
    (hl : RightLimitZero (orientedInterior I z) (fun r ↦ ‖θ (z * r) - a‖)) :
    let L := I ∩ {t | 0 ≤ z * (t - s)}
    IsCompact (closure (θ '' L)) ∧ closure (θ '' L) ⊆ U := by
  intro L
  let J := orientedInterior I z
  let b := sSup (((↑) : ℝ → EReal) '' J)
  let D := Icc ((z * s : ℝ) : EReal) b
  let g : EReal → Point n := fun r ↦ if r = b then a else θ (z * r.toReal)
  have hJ : Convex ℝ J := hi.interior.linear_preimage (LinearMap.mul ℝ ℝ z)
  have hsJ : z * s ∈ J := by
    change z * (z * s) ∈ interior I
    rwa [sign_twice hz]
  have hlt (r : ℝ) (hr : r ∈ J) : (r : EReal) < b := by
    obtain ⟨t, ht, ht'⟩ := oriented_later (show z * r ∈ interior I from hr) hz
    rw [sign_twice hz] at ht'
    refine lt_sSup_iff.mpr ⟨↑(z * t), ⟨z * t, ?_, rfl⟩, EReal.coe_lt_coe_iff.mpr ht'⟩
    change z * (z * t) ∈ interior I
    rwa [sign_twice hz]
  have hfinite (r : EReal) (hr : r ∈ D) (hrb : r ≠ b) :
      r ≠ ⊤ ∧ r ≠ ⊥ ∧ r.toReal ∈ J := by
    have hr' := lt_of_le_of_ne hr.2 hrb
    have ht := (hr'.trans_le le_top).ne
    have hb := ((EReal.bot_lt_coe _).trans_le hr.1).ne'
    have he := EReal.coe_toReal ht hb
    obtain ⟨_, ⟨u, hu', rfl⟩, hru⟩ := lt_sSup_iff.mp hr'
    refine ⟨ht, hb, hJ.ordConnected.out hsJ hu' ⟨?_, ?_⟩⟩
    · rw [← EReal.coe_le_coe_iff, he]
      exact hr.1
    · rw [← EReal.coe_le_coe_iff, he]
      exact hru.le
  have hga : g b = a := ite_eq_left rfl
  have hg : ContinuousOn g D := by
    intro r hr
    by_cases hrb : r = b
    · subst r
      change Tendsto g (𝓝[D] b) (𝓝 (g b))
      rw [hga, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨u, hu', hnear⟩ := hl ε hε
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (hlt u hu'))] with r hr hr'
      by_cases h : r = b
      · simpa [h, hga] using hε
      obtain ⟨ht, hb, hm⟩ := hfinite r hr h
      rw [show g r = θ (z * r.toReal) from ite_eq_right h, dist_eq_norm]
      apply hnear r.toReal hm
      rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal ht hb]
      exact hr'
    · obtain ⟨ht, hb, hm⟩ := hfinite r hr hrb
      have htθ := hc.continuousAt (mem_interior_iff_mem_nhds.mp
        (show z * r.toReal ∈ interior I from hm))
      have hreal : ContinuousAt EReal.toReal r := EReal.tendsto_toReal ht hb
      have hcomp : ContinuousAt (fun x : EReal ↦ θ (z * x.toReal)) r :=
        htθ.comp (f := fun x : EReal ↦ z * x.toReal) (continuousAt_const.mul hreal)
      apply ContinuousAt.continuousWithinAt
      apply hcomp.congr_of_eventuallyEq
      filter_upwards [isOpen_ne.mem_nhds hrb] with x hx
      exact ite_eq_right hx
  have hgu : MapsTo g D U := by
    intro r hr
    by_cases h : r = b
    · rwa [h, hga]
    rw [show g r = θ (z * r.toReal) from ite_eq_right h]
    exact hu (interior_subset (show z * r.toReal ∈ interior I from (hfinite r hr h).2.2))
  -- The extension agrees with the original trajectory on all of L by density.
  let e : ℝ → EReal := fun t ↦ ↑(z * t)
  have he : Continuous e := continuous_coe_real_ereal.comp (continuous_const.mul continuous_id)
  obtain ⟨hcv, hne⟩ := local_interval hi hs hz
  have hdense : L ⊆ closure (interior L) := by
    rw [hcv.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure
  have he₀ (t : ℝ) (ht : t ∈ interior L) : e t ∈ D ∧ e t ≠ b := by
    have ht' : z * t ∈ J := by
      change z * (z * t) ∈ interior I
      rw [sign_twice hz]
      exact interior_mono (show L ⊆ I from inter_subset_left) ht
    have hts : 0 ≤ z * (t - s) := (interior_subset ht).2
    rw [mul_sub, sub_nonneg] at hts
    exact ⟨⟨EReal.coe_le_coe_iff.mpr hts, (hlt _ ht').le⟩, (hlt _ ht').ne⟩
  have hem : MapsTo e L D :=
    hdense.trans (closure_minimal (fun t ht ↦ (he₀ t ht).1) (isClosed_Icc.preimage he))
  have heq : EqOn (g ∘ e) θ (interior L) := by
    intro t ht
    change g (e t) = θ t
    rw [show g (e t) = θ (z * (e t).toReal) from ite_eq_right (he₀ t ht).2]
    simp only [e, EReal.toReal_coe, sign_twice hz]
  have heq' := heq.of_subset_closure (hg.comp he.continuousOn hem)
    (hc.mono (show L ⊆ I from inter_subset_left)) interior_subset hdense
  have hk : IsCompact (g '' D) := isCompact_Icc.image_of_continuousOn hg
  have hsub : closure (θ '' L) ⊆ g '' D := by
    apply closure_minimal _ hk.isClosed
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨e t, hem ht, heq' ht⟩
  exact ⟨hk.of_isClosed_subset isClosed_closure hsub, hsub.trans hgu.image_subset⟩

#print axioms local_image_closure_original

/-- Corollary 1.2 (cor:locally-definable).
Apply 7.2, extend the trajectory to its terminal end, take a finite
definable cover of the compact image closure, and restrict 1.1. -/
theorem local_incidence_original : LocalIncidenceStatement := by
  intro S n U ho F hF hf A _ ha I hi s hs z hz a hau θ hc hu hd hl
  obtain ⟨R, hR, hb⟩ := local_balls ho hf ha hau
  have hlim := local_limits open_cluster_original ho hF hR hb hi hs hz hc hu hd hl
  obtain ⟨hk, hku⟩ := local_image_closure_original hau hi hs hz hc.continuousOn hu hlim
  obtain ⟨W, hw, hwk⟩ := local_cover ho hf ha hk hku
  let L := I ∩ {t | 0 ≤ z * (t - s)}
  have hsub : L ⊆ I := inter_subset_left
  have hmap : MapsTo θ L W := fun t ht ↦ hwk (subset_closure ⟨t, ht, rfl⟩)
  obtain ⟨hconv, hne⟩ := local_interval hi hs hz
  have hresult := euclidean_original S n W hw.isOpen F (hF.mono hw.subset) hw.energy
    (A ∩ W) inter_subset_right hw.target L hconv hne θ (hc.mono hsub) hmap
    (fun t ht ↦ (hd t (hsub ht)).mono hsub)
  have he : L ∩ θ ⁻¹' (A ∩ W) = (I ∩ θ ⁻¹' A) ∩ {t | 0 ≤ z * (t - s)} := by
    ext t
    exact ⟨fun h ↦ ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩, fun h ↦
      ⟨⟨h.1.1, h.2⟩, h.1.2, hmap (show t ∈ L from ⟨h.1.1, h.2⟩)⟩⟩
  rwa [he] at hresult

#print axioms local_incidence_original

end DefinableGradient
