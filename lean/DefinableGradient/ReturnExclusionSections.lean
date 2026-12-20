module

public import DefinableGradient.ReturnExclusionBand
public import DefinableGradient.CapTestOriginal

/-! # Restriction to the common boundary-section domain -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable (B : Band) {W : Set (Point (B.C.m + 1))}

/-- Proposition 6.8 (prop:return, eq:return-graphs and eq:return-end-norm).
Restrict the band to the open member O₃, leaving all the selected
data and both traces unchanged. -/
def restrict_band (hW : W ∈ B.C.polarFamily) (hw : IsOpen W) (hs : W ⊆ B.O) : Band := by
  have ht : W ×ˢ Ioo 0 B.radius ⊆ B.O ×ˢ Ioo 0 B.radius := prod_mono_left hs
  refine { B with
    O := W
    base := ⟨hW,hw,hs.trans B.base.2.2⟩
    regular := ?_
    selected := fun t h ↦ B.selected t (ht h)
    ends := ?_
    labels := fun y h ↦ B.labels y (hs h)
    limit_data := fun t h ↦ B.limit_data t (ht h)
    derivatives := fun y h ↦ B.derivatives y (hs h)
    limits := ?_
    trace := fun r hr y hy ↦ B.trace r hr y (hs hy) }
  · obtain ⟨hF,hFd,hσ,hσd,hcap,hV,hVd,hP,hPd⟩ := B.regular
    exact ⟨hF.mono ht,band_restrict B.toCapData one_pos hW hs hFd,
      hσ.mono ht,band_restrict B.toCapData B.C.k.pos hW hs hσd,hcap.mono_left ht,
      hV.mono ht,band_restrict B.toCapData (Nat.succ_pos _) hW hs hVd,
      hP.mono ht,band_restrict B.toCapData B.C.k.pos hW hs hPd⟩
  · intro r hr
    obtain ⟨he,hed,hσ,hσd,hcap,h,hd⟩ := B.ends r hr
    have hn : 0 < B.C.m + 1 := Nat.succ_pos _
    exact ⟨he.mono hs,B.C.S.defMap_subset hn one_pos hed hW.2.1 hs,
      hσ.mono hs,B.C.S.defMap_subset hn B.C.k.pos hσd hW.2.1 hs,hcap.mono_left hs,
      h.mono hs,B.C.S.defMap_subset hn (Nat.add_pos_left hn _) hd hW.2.1 hs⟩
  · intro y hy r hr
    obtain ⟨hj,hd⟩ := B.limits y (hs hy) r hr
    exact ⟨hj.mono_left (nhdsWithin_mono _ ht),hd⟩

/-- Proposition 6.8 (prop:return, eq:return-tests). Use the same finite
enumeration of the interior sections on every restricted band. -/
def sections {I : Set ℕ+} {α : ℕ+ → Point (B.C.m + 1) → ℝ}
    (hW : W ∈ B.C.polarFamily) (hw : IsOpen W) (hs : W ⊆ B.O)
    (hI : I.Finite) (hα : ∀ i ∈ I, ContDiffOn ℝ 2 (α i) W ∧ MapsTo (α i) W (Ioo 0 B.radius) ∧
      B.C.S.DefScalar W (α i)) : Sections :=
  { toBand := restrict_band B hW hw hs
    I := I
    finite := hI
    α := α
    sections := fun i hi ↦ ⟨(hα i hi).1.of_le (by norm_num),(hα i hi).2⟩ }

#print axioms restrict_band
#print axioms sections


end DefinableGradient.Polar.Exclusion
