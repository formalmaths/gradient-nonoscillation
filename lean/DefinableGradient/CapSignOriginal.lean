module

public import DefinableGradient.CapSignContact

/-! # Downward crossing on the full level -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

/-- Lemma 5.13 (nri:cap:sign). Downward crossing on a full level. -/
theorem downward_original : DownwardStatement := by
  intro D y hy s hs hu t l hl
  refine ⟨(Downward.trial D hy hs).2,Downward.projection D hy hs hu,?_,
    fun _ hc hω he ↦ Downward.trajectory D hy hs hl hc hω he,?_⟩
  · intro z hz hf
    obtain ⟨h,h'⟩ := Downward.full_level D hy hs hu hl hz hf
    have hγ := ((Square.gamma_le D (y := y) (s := s) (v := D.L.Y (y,z))).mp le_rfl).1
    exact ⟨h.trans_le (neg_nonpos.mpr ((norm_nonneg _).trans hγ)),h'⟩
  · intro i hi z hz ha hf
    exact ⟨(Downward.contact D hy hs hu hl hi ha hz hf).1,Downward.decided D hy hs hu hl hi ha⟩

#print axioms downward_original

end DefinableGradient.Bands
