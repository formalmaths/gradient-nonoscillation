module

public import DefinableGradient.FootEquations

/-! # Twice continuous differentiability of the disk equation -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)

/-- Lemma 3.13 (nri:glorder:dual), the C³ graph and its C² Jacobian. -/
theorem graph_regular :
    ContDiffOn ℝ 3 C.P C.U ∧ ContDiffOn ℝ 2 (jacobian C.P) C.U := by
  have hp : ContDiffOn ℝ 3 C.P C.U :=
    ((unpack C.m C.k.val).symm.contDiff.comp_contDiffOn
      (contDiffOn_id.prodMk C.smoothH)).congr (fun _ hy ↦ C.position.2 _ hy)
  let A : (Point C.m →L[ℝ] Point (dim C.m C.k)) →L[ℝ]
      Matrix (Fin (dim C.m C.k)) (Fin C.m) ℝ :=
    ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).symm.toLinearMap
      ).toContinuousLinearMap
  have hd : ContDiffOn ℝ 2 (fderiv ℝ C.P) C.U := hp.fderiv_of_isOpen C.base.1 (by norm_num)
  exact ⟨hp,A.contDiff.comp_contDiffOn hd⟩

/-- Lemma 3.13 (nri:glorder:dual), the gradient in the chosen jet is C². -/
theorem grad_regular : ContDiffOn ℝ 2 (gradient C.a) C.U := by
  have hd : ContDiffOn ℝ 2 (fderiv ℝ C.a) C.U :=
    C.width.1.fderiv_of_isOpen C.base.1 (by norm_num)
  exact (InnerProductSpace.toDual ℝ (Point C.m)).symm.toContinuousLinearEquiv.contDiff
    |>.comp_contDiffOn hd

/-- Lemma 3.13 (nri:glorder:dual). Apply the chain rule
to both equations on the entire enlarged product. -/
theorem regular
    (hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y, z, u) = (y, C.a y, gradient C.a y, z, u)) :
    ContDiffOn ℝ 2 (residual C ι) (box C) ∧ ContDiffOn ℝ 2 (chord C ι) (box C) := by
  let X := (Point C.m × Point C.k) × Point C.m
  let y := fun p : X ↦ p.1.1
  let z := fun p : X ↦ p.1.2
  let s := fun p : X ↦ p.2
  have hy : ContDiffOn ℝ 2 y (box C) := contDiffOn_fst.fst
  have hz : ContDiffOn ℝ 2 z (box C) := contDiffOn_fst.snd
  have hs : ContDiffOn ℝ 2 s (box C) := contDiffOn_snd
  have hy' : MapsTo y (box C) C.U := fun _ hp ↦ hp.1.1.1
  have ha := (C.width.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp hy hy'
  have hu : MapsTo (fun p ↦ shift C (y p) (s p)) (box C) C.U :=
    fun _ hp ↦ (domain C).2.2 _ hp.1.1 _ hp.2
  have hu' : ContDiffOn ℝ 2 (fun p ↦ shift C (y p) (s p)) (box C) := hy.add (ha.smul hs)
  obtain ⟨hp,hj⟩ := graph_regular C
  have hp' := hp.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hw : ContDiffOn ℝ 2 (chord C ι) (box C) :=
    ((ha.inv (fun _ hx ↦ (C.width.2.1 _ (hy' hx)).ne')).smul
      ((hp'.comp hu' hu).sub (hp'.comp hy hy'))).congr (fun _ hx ↦ (equations C ι hi hx).1)
  have hm := (chartAction.contDiff.comp_contDiffOn (C.smoothM.comp hy hy')).clm_apply hw
  have ht : ContDiffOn ℝ 2 (fun u ↦ (jacobian C.P u)ᵀ) C.U :=
    FrameCalc.smooth_transpose (j := 2) hj
  have hl := (chartAction.contDiff.comp_contDiffOn (ht.comp hy hy')).clm_apply hm
  have hg := (contDiffOn_const (c := (2 : ℝ)⁻¹)).mul
    (((contDiffOn_const (c := (1 : ℝ))).sub (hz.norm_sq (𝕜 := ℝ))).sub (hw.inner ℝ hm))
  exact ⟨(hl.sub (hg.smul ((grad_regular C).comp hy hy'))).congr
    (fun _ hx ↦ (equations C ι hi hx).2),hw⟩

#print axioms graph_regular
#print axioms grad_regular
#print axioms regular

end DefinableGradient.NormalChart.Foot
