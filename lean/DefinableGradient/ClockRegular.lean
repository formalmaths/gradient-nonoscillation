module

public import DefinableGradient.ClockCases
public import DefinableGradient.ClockPrimitive

/-! # The regular tail of the oriented clock -/

@[expose] public section
noncomputable section
namespace DefinableGradient

open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace Observations.Clock
open Blocks

variable {P : Set ℝ} {τ : ℝ → ℝ}

/-- Corollary 8.2 (nri:clocks, between eq:obs-fibres and eq:obs-lift).
There is no greatest clock value. The intermediate value theorem gives
an interior clock value after which the whole image stays in the interior. -/
theorem clock_range (hP : P.Nonempty) (hc : Convex ℝ P) (ht : ContinuousOn τ P)
    (hm : MonotoneOn τ P) (hl : ∀ s ∈ P, ∃ t ∈ P, τ s < τ t) :
    let K := interior (τ '' P)
    K.Nonempty ∧ IsOpen K ∧ Convex ℝ K ∧ ∃ b ∈ P, τ b ∈ K ∧
      ∀ r ∈ P ∩ Ioi b, τ r ∈ K := by
  intro K
  have hi := (hc.isPreconnected.image τ ht).ordConnected
  have hmem (r) (hr : r ∈ P) (t) (ht : t ∈ P) (h : τ r < τ t) : τ t ∈ K := by
    obtain ⟨s, hs, hts⟩ := hl t ht
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (Icc_mem_nhds h hts)
      (hi.out (mem_image_of_mem _ hr) (mem_image_of_mem _ hs)))
  obtain ⟨r, hr⟩ := hP
  obtain ⟨b, hb, hlt⟩ := hl r hr
  have h := hmem _ hr _ hb hlt
  exact ⟨⟨_, h⟩, isOpen_interior, (convex_iff_ordConnected.mpr hi).interior,
    b, hb, h, fun t ht ↦ hmem _ hr _ ht.1 (hlt.trans_le (hm hb ht.1 (le_of_lt ht.2)))⟩

/-- Corollary 8.2 (nri:clocks, regular tail and eq:obs-primitive).
Starting with the original trajectory in the nonattainment case,
choose c and d, integrate the clock, descend to its image and verify
the equation for the resulting path on the entire open K. -/
theorem reparametrize (C : Clock) {z : ℝ} (hz : z ∈ C.Z)
    (hl : ¬ ∃ s ∈ oriented C.I z, ∀ t ∈ oriented C.I z,
      z * C.F (turn C.θ z s) ≤ z * C.F (turn C.θ z t)) :
    let O := oriented C.I z
    let x := turn C.θ z
    ∃ d ∈ O ∩ Ioi (C.T z), ∃ b ∈ O ∩ Ioi d, ∃ (τ : ℝ → ℝ) (y : ℝ → Point C.n),
      let P := O ∩ Ioi d
      let K := interior (τ '' P)
      ContinuousOn τ P ∧ MonotoneOn τ P ∧ (∀ t ∈ P, ∃ s ∈ P, τ t < τ s) ∧
      Convex ℝ K ∧ τ b ∈ K ∧ (∀ r ∈ P, y (τ r) = x r) ∧ MapsTo y K C.U ∧
      ContDiffOn ℝ 1 y K ∧ ∀ u ∈ K, HasDerivAt y (z • C.X (y u)) u := by
  intro O x
  have ho : IsOpen O := by
    rw [show O = _ from C.oriented_eq hz]
    exact isOpen_interior.preimage (continuous_const.mul continuous_id)
  have hcv := C.oriented_convex hz
  have hmap := C.turn_maps hz
  let G := fun w ↦ z * C.F w
  let E := {w ∈ C.U | gradient G w = 0}
  let V := fun w ↦ z • C.X w
  let μ := fun r ↦ C.rate (z * r)
  obtain ⟨hx, hm, hder, _, _, hanti, _⟩ := C.energy hz
  obtain ⟨hG, hdG, _, hX⟩ := C.scaled_potential hz
  obtain ⟨hdrop, c, hc, hcut⟩ := avoid_levels hanti hl (G '' E)
    (critical_values C.S C.hU.1 hG hdG) (C.parameters z hz).2.1 ho
  have hpos (r) (hr : r ∈ O ∩ Ioi c) : 0 < ‖V (x r)‖ := by
    apply norm_pos_iff.mpr
    intro hv
    have hgrad : -Matrix.toEuclideanLin (C.M (x r)) (V (x r)) = gradient G (x r) :=
      (field_equation _ _ (C.hM.2 _ (hmap hr.1)).2).mpr (hX _ (hmap hr.1))
    rw [hv, map_zero, neg_zero] at hgrad
    exact hcut r hr ⟨x r, ⟨hmap hr.1, hgrad.symm⟩, rfl⟩
  obtain ⟨d, hd, hcd⟩ := later ho hc.1
  let P := O ∩ Ioi d
  have hP := hcv.inter (convex_Ioi d)
  have hp (r) (hr : r ∈ O) : 0 ≤ μ r := by
    have h : r ∈ (fun r ↦ z * r) ⁻¹' interior C.I := by rw [← C.oriented_eq hz]; exact hr
    exact C.hrate.1 _ h
  have hv : ContinuousOn V C.U := (continuousOn_const (c := z)).smul C.fields.1
  have hvx := hv.comp (path_continuous ho hx) hmap
  have hde : ∀ᵐ r : ℝ, r ∈ O → HasDerivAt x (μ r • V (x r)) r := by
    filter_upwards [hder] with r hr h
    simpa only [V, smul_smul] using hr h
  let τ := fun t ↦ ∫ r in d..t, μ r
  obtain ⟨hτ, hmon, ha⟩ := integrated ho hcv (show d ∈ O ∩ Ioi c from ⟨hd, hcd⟩)
    hx hm hp hvx hpos hde
  have hsup (s) (hs : s ∈ P) : ∃ t ∈ P, τ s < τ t := by
    obtain ⟨t, ht, hst, he⟩ := hdrop s hs.1
    have ht' : t ∈ P := ⟨ht, lt_trans hs.2 hst⟩
    refine ⟨t, ht', lt_of_le_of_ne (hmon hs ht' hst.le) ?_⟩
    intro eq
    obtain ⟨r, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst.le)
      (hvx.norm.mono ((convex_iff_ordConnected.mp hcv).out hs.1 ht))
    have hi : ‖x t - x s‖ ≤ ‖V (x r)‖ * (τ t - τ s) :=
      (ha s hs t ht' hst.le).2.2 _ (fun _ h ↦ hmax h)
    rw [eq, sub_self, mul_zero] at hi
    have heq : x t = x s := sub_eq_zero.mp (norm_le_zero_iff.mp hi)
    exact he.ne (congrArg G heq)
  obtain ⟨e, he, hde'⟩ := later ho hd
  obtain ⟨_, _, hk, b, hb, hτb, _⟩ := clock_range (show P.Nonempty from ⟨e, he, hde'⟩)
    hP hτ hmon hsup
  obtain ⟨y, hy, _, hlip⟩ := lift hP (hvx.mono inter_subset_left) hτ hmon
    (fun s hs t ht h ↦ (ha s hs t ht h).2.2)
  have hyU : MapsTo y (interior (τ '' P)) C.U := by
    intro u hu
    obtain ⟨r, hr, rfl⟩ := interior_subset hu
    rw [hy _ hr]
    exact hmap hr.1
  refine ⟨d, ⟨hd, lt_trans hc.2 hcd⟩, b, hb, τ, y, hτ, hmon, hsup, hk, hτb, hy, hyU, ?_⟩
  exact lifted_flow (μ := μ) hP hmon rfl hk (hv.comp hlip.continuousOn hyU)
    (fun s hs t ht h ↦ ⟨(ha s hs t ht h).1, (ha s hs t ht h).2.1⟩)
    (fun s hs t ht ↦ hx s hs.1 t ht.1) hy (hde.mono fun _ h hr ↦ h hr.1)

#print axioms clock_range
#print axioms reparametrize

end Observations.Clock

end DefinableGradient
