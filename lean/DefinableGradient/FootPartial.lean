module

public import DefinableGradient.FootAngular

/-! # Base derivative of the scaled chord -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)
variable {y s : Point C.m} {z : Point C.k}

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:partial), derivative of the
chord in the base variable. Apply the product rule to a times the chord. -/
theorem partial_chord
    (hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y, z, u) = (y, C.a y, gradient C.a y, z, u))
    (hy : y ∈ base C) (hz : z ∈ enlarged C) (hs : s ∈ closedUnit C) :
    let w := fun x ↦ chord C ι ((x, z), s)
    C.a y • fderiv ℝ w y =
      (fderiv ℝ C.P (shift C y s)).comp
        (ContinuousLinearMap.id ℝ _ + (fderiv ℝ C.a y).smulRight s) -
        fderiv ℝ C.P y - (fderiv ℝ C.a y).smulRight (w y) := by
  intro w
  have hs' : s ∈ displacements C := Metric.closedBall_subset_ball one_lt_two hs
  have hu := (domain C).2.2 _ hy _ hs'
  have ha := (C.width.1.contDiffAt (C.base.1.mem_nhds hy.1)).differentiableAt (by norm_num)
  have hp (x) (hx : x ∈ C.U) :=
    ((graph_regular C).1.contDiffAt (C.base.1.mem_nhds hx)).differentiableAt (by norm_num)
  have ht : DifferentiableAt ℝ w y :=
    (((regular C ι hi).2.contDiffAt ((open_box C).mem_nhds
      (show ((y,z),s) ∈ box C from ⟨⟨hy,hz⟩,hs'⟩))).differentiableAt (by norm_num)).comp
      (f := fun x ↦ ((x,z),s)) y
      ((differentiableAt_id.prodMk (differentiableAt_const z)).prodMk (differentiableAt_const s))
  have h₁ := ha.hasFDerivAt.smul ht.hasFDerivAt
  have h₂ := (hasFDerivAt_id y).add (ha.hasFDerivAt.smul_const s)
  have h₃ := ((hp _ hu).hasFDerivAt.comp y h₂).sub (hp y hy.1).hasFDerivAt
  have he : C.a • w =ᶠ[𝓝 y] fun x ↦ C.P (shift C x s) - C.P x := by
    filter_upwards [(domain C).2.1.mem_nhds hy] with x hx
    have h := (equations C ι hi (p := ((x,z),s)) ⟨⟨hx,hz⟩,hs'⟩).1
    dsimp only at h
    change C.a x • w x = _
    rw [show w x = _ from h,smul_inv_smul₀ (C.width.2.1 _ hx.1).ne']
  exact eq_sub_iff_add_eq.mpr (h₁.unique (h₃.congr_of_eventuallyEq he))

#print axioms partial_chord

end DefinableGradient.NormalChart.Foot
