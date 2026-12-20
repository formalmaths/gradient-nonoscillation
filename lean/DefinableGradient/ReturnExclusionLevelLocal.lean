module

public import DefinableGradient.ReturnExclusionRadialPoints
public import DefinableGradient.ReturnExclusionInverseChart
public import DefinableGradient.ReturnMeasureBadLines

/-! # Regular level crossings are isolated -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

/-- Proposition 6.8 (prop:return, eq:return-level-count).
At a regular crossing, the inverse function theorem supplies a
local left inverse. The strictly positive absolute level fixes
the sign in a neighborhood of this point. -/
theorem isolated_level {D : Set (ℝ × ℝ)} {t f : ℝ × ℝ → ℝ} {s a : ℝ} {p : ℝ × ℝ}
    (ho : IsOpen D) (ht : ContDiffOn ℝ 1 t D) (hf : ContDiffOn ℝ 1 f D)
    (ha : 0 < a) (hp : p ∈ D) (hs : t p = s) (he : |f p| = a)
    (hd : LinearMap.det (fderiv ℝ (fun x ↦ (t x, f x)) p).toLinearMap ≠ 0) :
    ∀ᶠ u in 𝓝 p, t u = s → |f u| = a → u = p := by
  let F := fun x ↦ (t x, f x)
  let L := (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hd)).toContinuousLinearEquiv
  have hc : ContDiffAt ℝ 1 F p := (ht.prodMk hf).contDiffAt (ho.mem_nhds hp)
  have hL : HasFDerivAt F (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) p := by
    have h : (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ F p := by
      apply ContinuousLinearMap.ext
      intro x
      exact LinearMap.equivOfIsUnitDet_apply _ _
    rw [h]
    exact (hc.differentiableAt one_ne_zero).hasFDerivAt
  have hi := (hc.hasStrictFDerivAt hL one_ne_zero).eventually_left_inverse
  have hne : f p ≠ 0 := abs_pos.mp (he.trans_gt ha)
  have hcont := hf.continuousOn.continuousAt (ho.mem_nhds hp)
  have hsign : ∀ᶠ u in 𝓝 p, |f u| = a → f u = f p := by
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [hcont.eventually (gt_mem_nhds h)] with u hu
      rw [← he,abs_of_neg h,abs_of_neg hu]
      exact fun h ↦ neg_injective h
    · filter_upwards [hcont.eventually (lt_mem_nhds h)] with u hu
      rw [← he,abs_of_pos h,abs_of_pos hu]
      exact id
  filter_upwards [hi,hsign] with u hu hv
  intro ht' hf'
  have heq : F u = F p := Prod.ext (ht'.trans hs.symm) (hv hf')
  rw [heq,hi.self_of_nhds] at hu
  exact hu.symm

#print axioms isolated_level

end DefinableGradient.Polar.Exclusion
