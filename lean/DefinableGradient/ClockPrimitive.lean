module

public import DefinableGradient.ClockLift
public import DefinableGradient.OpenTime

/-! # The primitive and the regular lifted equation -/

@[expose] public section
noncomputable section
namespace DefinableGradient

open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace Observations.Clock
open Blocks

variable {n : ℕ} {x y : ℝ → Point n} {V : Point n → Point n}
    {P K : Set ℝ} {τ μ : ℝ → ℝ}

/-- Corollary 8.2 (nri:clocks, eq:obs-primitive).
Compose the primitive of the continuous field with the integrated clock.
The a.e. chain rule and the two absolute continuity statements justify
the equality even where the clock derivative vanishes. -/
theorem primitive (ho : IsOpen K) (hk : Convex ℝ K) (hv : ContinuousOn (V ∘ y) K)
    {s t : ℝ} (hst : s ≤ t) (hτ : MonotoneOn τ (Icc s t))
    (ha : AbsolutelyContinuousOnInterval τ s t)
    (hd : ∀ᵐ r : ℝ, r ∈ Icc s t → HasDerivAt τ (μ r) r)
    (hI : MapsTo τ (Icc s t) K)
    (hx : AbsolutelyContinuousOnInterval x s t)
    (he : ∀ r ∈ Icc s t, y (τ r) = x r)
    (hder : ∀ᵐ r : ℝ, r ∈ Icc s t → HasDerivAt x (μ r • V (x r)) r) :
    y (τ t) - y (τ s) = (∫ r in s..t, μ r • V (y (τ r))) ∧
    (∫ r in s..t, μ r • V (y (τ r))) = ∫ u in τ s..τ t, V (y u) := by
  have hs := left_mem_Icc.mpr hst
  have ht := right_mem_Icc.mpr hst
  let f := fun u ↦ ∫ v in τ s..u, V (y v)
  have hf (u) (hu : u ∈ K) : HasDerivAt f (V (y u)) u :=
    intervalIntegral.integral_hasDerivAt_right
      (hv.mono ((convex_iff_ordConnected.mp hk).uIcc_subset (hI hs) hu)).intervalIntegrable
      (hv.stronglyMeasurableAtFilter ho u hu) (hv.continuousAt (ho.mem_nhds hu))
  have hc : ContDiffOn ℝ 1 f K := by
    refine (contDiffOn_one_iff_derivWithin ho.uniqueDiffOn).mpr
      ⟨fun u hu ↦ (hf _ hu).differentiableAt.differentiableWithinAt, ?_⟩
    exact hv.congr fun u hu ↦ (hf _ hu).hasDerivWithinAt.derivWithin (ho.uniqueDiffOn _ hu)
  have hsub := (convex_iff_ordConnected.mp hk).out (hI hs) (hI ht)
  obtain ⟨L, hL⟩ := (hc.mono hsub).exists_lipschitzOnWith one_ne_zero
    (convex_Icc _ _) isCompact_Icc
  have hm : MapsTo τ (uIcc s t) (Icc (τ s) (τ t)) := by
    rw [uIcc_of_le hst]
    exact fun _ h ↦ ⟨hτ hs h h.1, hτ h ht h.2⟩
  have hcomp := hL.comp_absolutelyContinuousOnInterval hm ha
  constructor
  · rw [he s hs, he t ht]
    refine (ac_increment (V := fun r ↦ μ r • V (y (τ r))) hst hx ?_).2.symm
    filter_upwards [hder] with r hr h
    rw [he _ h]
    exact hr h
  · have h := (ac_increment (V := fun r ↦ μ r • V (y (τ r))) hst hcomp
      (hd.mono fun r h hr ↦ (hf _ (hI hr)).scomp r (h hr))).2
    simpa only [Function.comp_apply, f, intervalIntegral.integral_same, sub_zero] using h

/-- Corollary 8.2 (nri:clocks, just after eq:obs-primitive).
Any two points of the open clock image have preimages. Apply the
primitive identity to those preimages and differentiate the integral. -/
theorem lifted_flow (hp : Convex ℝ P) (hm : MonotoneOn τ P) (hK : K = interior (τ '' P))
    (hk : Convex ℝ K) (hv : ContinuousOn (V ∘ y) K)
    (ha : ∀ s ∈ P, ∀ t ∈ P, s ≤ t → AbsolutelyContinuousOnInterval τ s t ∧
      (∀ᵐ r : ℝ, r ∈ Icc s t → HasDerivAt τ (μ r) r))
    (hx : LocAC x P) (he : ∀ r ∈ P, y (τ r) = x r)
    (hder : ∀ᵐ r : ℝ, r ∈ P → HasDerivAt x (μ r • V (x r)) r) :
    ContDiffOn ℝ 1 y K ∧ ∀ u ∈ K, HasDerivAt y (V (y u)) u := by
  have ho : IsOpen K := hK.symm ▸ isOpen_interior
  have sub : K ⊆ τ '' P := hK.symm ▸ interior_subset
  have inc (u) (hu : u ∈ K) (v) (hv' : v ∈ K) (h : u < v) :
      y v - y u = ∫ q in u..v, V (y q) := by
    obtain ⟨s, hs, rfl⟩ := sub hu
    obtain ⟨t, ht, rfl⟩ := sub hv'
    have hst := (hm.reflect_lt hs ht h).le
    have hsub := (convex_iff_ordConnected.mp hp).out hs ht
    have hI : MapsTo τ (Icc s t) K := fun _ hr ↦
      (convex_iff_ordConnected.mp hk).out hu hv'
        ⟨hm hs (hsub hr) hr.1, hm (hsub hr) ht hr.2⟩
    obtain ⟨h₁, h₂⟩ := primitive ho hk hv hst (hm.mono hsub) (ha _ hs _ ht hst).1
      (ha _ hs _ ht hst).2 hI (hx _ hs _ ht hst) (fun r hr ↦ he r (hsub hr))
      (hder.mono fun _ h hr ↦ h (hsub hr))
    exact h₁.trans h₂
  have hd (u) (hu : u ∈ K) : HasDerivAt y (V (y u)) u := by
    have h := intervalIntegral.integral_hasDerivAt_right
      (hv.mono ((convex_iff_ordConnected.mp hk).uIcc_subset hu hu)).intervalIntegrable
      (hv.stronglyMeasurableAtFilter ho u hu) (hv.continuousAt (ho.mem_nhds hu))
    apply (h.add_const (y u)).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hu] with v hv'
    apply sub_eq_iff_eq_add.mp
    rcases lt_trichotomy u v with h|rfl|h
    · exact inc _ hu _ hv' h
    · rw [sub_self, intervalIntegral.integral_same]
    · rw [intervalIntegral.integral_symm]
      exact (neg_sub _ _).symm.trans (congrArg Neg.neg (inc _ hv' _ hu h))
  refine ⟨(contDiffOn_one_iff_derivWithin ho.uniqueDiffOn).mpr
    ⟨fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt, ?_⟩, hd⟩
  exact hv.congr fun u hu ↦ (hd _ hu).hasDerivWithinAt.derivWithin (ho.uniqueDiffOn _ hu)

#print axioms primitive
#print axioms lifted_flow

end Observations.Clock

end DefinableGradient
