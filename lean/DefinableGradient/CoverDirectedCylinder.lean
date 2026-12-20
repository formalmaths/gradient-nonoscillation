module

public import DefinableGradient.CoverBands
public import DefinableGradient.FourthCoordinate

/-! # Transverse directions for cylinders -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Cover
open Formula Minimum OMinimal

/-- Lemma 2.37 (pre:cover), a transverse direction for the base gives
a transverse direction on the cylinder for any choice of final coordinate. -/
theorem Transverse.cylinder {m : ℕ} {B : Set (Point m)} {u : Point m} {K : ℝ}
    {z : Point (m + 1)} (hk : 0 < K) (h : Transverse B u K (fstCoord m 1 z)) (t : ℝ) :
    Transverse (fstCoord m 1 ⁻¹' B) (concatenate u (singletonCoord t)) K z := by
  have hc : Continuous (fstCoord m 1) := continuous_fst.comp (splitHomeo m).symm.continuous
  have hp := hc.continuousWithinAt (x := z) (s := fstCoord m 1 ⁻¹' B)
  have he := hp.tendsto_nhdsWithin (show MapsTo (fstCoord m 1) (fstCoord m 1 ⁻¹' B) B
    from fun _ hw ↦ hw)
  filter_upwards [he.eventually h] with w hw
  intro s
  refine (hw s).trans (mul_le_mul_of_nonneg_left ?_ hk.le)
  have hn (p : Point (m + 1)) : ‖fstCoord m 1 p‖ ≤ ‖p‖ := by
    have h' := Fourth.norm_first (fstCoord m 1 p) (last m 1 p)
    rwa [split_coords] at h'
  have hq := hn (w - z - s • concatenate u (singletonCoord t))
  change ‖fstCoord m 1 w - fstCoord m 1 z -
    s • fstCoord m 1 (concatenate u (singletonCoord t))‖ ≤ _ at hq
  rwa [fstCoord_concat] at hq

#print axioms Transverse.cylinder

end DefinableGradient.Cover
