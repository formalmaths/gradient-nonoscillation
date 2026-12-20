module

public import DefinableGradient.WidthCells
public import DefinableGradient.GradientDef

/-! # Restriction of the normal chart using cylindrical cells -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Matrix OMinimal Formula Minimum Time Levels.BandCells

/-- Lemma 3.6(ii) (lem:width-restriction). The open-cell consequence
of C³ cell decomposition. First take a smooth cell for the scalar.
On its open part the gradient is definable. A second C² decomposition
for that gradient gives the extra derivative on the selected open cell. -/
theorem Normal.width_cell (C : Normal) (hm : 1 ≤ C.m) {a : Point C.m → ℝ}
    (ha : C.S.DefScalar C.U a) :
    ∃ W ⊆ C.U, IsOpen W ∧ C.S.DefSet W ∧ C.𝓙 ∩ C.B ⁻¹' W ∈ C.𝓓 ∧ ContDiffOn ℝ 3 a W := by
  have hu : C.𝓙 ∩ C.B ⁻¹' C.U ∈ C.𝓓 :=
    C.time.upward C.visits.1 (fun _ ht ↦ ⟨ht,(C.tube.1 (C.coords _ ht).1).1⟩)
      (fun _ ht ↦ C.time.domain C.visits.1 ht.1)
  obtain ⟨V,hs,ho,hd,hv,h⟩ :=
    C.open_trace hm hu C.base.2 one_pos (f := singletonCoord ∘ a) ha
  have hc : ContDiffOn ℝ 2 a V :=
    (EuclideanSpace.proj (0 : Fin 1) : Point 1 →L[ℝ] ℝ).contDiff.comp_contDiffOn h
  have hg := gradient_def C.S (n := ⟨C.m,hm⟩) ho (F := a) (hc.of_le (by norm_num))
    (C.S.defMap_subset hm one_pos ha hd hs)
  obtain ⟨W,hsub,hw,hwd,hW,hdg⟩ := C.open_trace hm hv hd hm hg
  refine ⟨W,hsub.trans hs,hw,hwd,hW,?_⟩
  have hder : ContDiffOn ℝ 2 (fderiv ℝ a) W := by
    have h' := (InnerProductSpace.toDual ℝ (Point C.m)).toContinuousLinearEquiv.contDiff
      |>.comp_contDiffOn hdg
    exact h'.congr (fun x _ ↦ (toDual_gradient (f := a) (x := x)).symm)
  rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen hw]
  exact ⟨(hc.mono hsub).differentiableOn (by norm_num),by simp,hder⟩

/-- Lemma 3.6 (lem:width-restriction), both parts. Use the existing
maximum and length argument, then select the open cell of the width
and compare distances to the complements. -/
theorem width_restriction_original : WidthRestrictionStatement := by
  intro C hm h0 δ H η hH hc hN a _ ha
  have h₁ := width_origin C hm h0 δ H η hH hc hN
  obtain ⟨W,hs,ho,hd,hw,ha'⟩ := C.width_cell hm ha
  exact ⟨h₁,W,hs,ho,hd,hw,ha',C.restrict_collar h0 hc hs⟩

#print axioms Normal.width_cell
#print axioms width_restriction_original

end DefinableGradient.NormalChart
