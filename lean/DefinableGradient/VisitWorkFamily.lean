module

public import DefinableGradient.VisitWorkPacket
public import DefinableGradient.DiskMetricRestriction
public import DefinableGradient.QuadraticSecondSelection
public import DefinableGradient.ClearanceVector

/-! # The restricted open family and its scalar derivative estimate -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.DiskWork
open Matrix OMinimal Formula Minimum Time NormalChart

variable (C : DiskVisits) {p : ℕ+} {O U E : Set (Point C.m)}
  {φ : Point C.m → Point p}

/-- Lemma 3.41 (lem:s3-work), restrict the family to 𝔘 and apply 3.8
to real-valued observations using the isometric coordinate in ℝ¹. -/
theorem restricted_family (hU : U ∈ C.family) (hu : IsOpen U) :
    let T := {E ∈ C.family | E ⊆ U}
    CompleteOpenFamily (m := ⟨C.m,C.positiveDim⟩) C.S U T ∧
    ∀ V ∈ T, IsOpen V → ∀ g : Point C.m → ℝ, Bornology.IsBounded (g '' V) →
      C.S.DefScalar V g → ContDiffOn ℝ 1 g V →
      FamilyLittleO (m := ⟨C.m,C.positiveDim⟩) (n := 0) T V
        (fun y ↦ C.a y • fderiv ℝ g y) (fun _ ↦ 1) := by
  refine ⟨DiskMetric.family_on C.toAnchored hU hu,?_⟩
  intro V hV ho g hb hd hc ε hε
  let F := Barrier.scalarIsometry.toContinuousLinearMap ∘ g
  have hf : ContDiffOn ℝ 1 F V :=
    Barrier.scalarIsometry.toContinuousLinearMap.contDiff.comp_contDiffOn hc
  have hb' : Bornology.IsBounded (F '' V) := by
    obtain ⟨K,hK⟩ := isBounded_iff_forall_norm_le.mp hb
    refine isBounded_iff_forall_norm_le.mpr ⟨K,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (Barrier.scalarIsometry.norm_map _).trans_le (hK _ (mem_image_of_mem g hx))
  obtain ⟨D,hD,h⟩ := C.toWidth.vector_estimate (q := 1) hV.1 ho hf hb' hd hε
  refine ⟨D,⟨hD,fun _ hx ↦ hV.2 (h _ hx).1⟩,?_⟩
  intro y hy hy'
  change Point C.m at y
  have ht := (h y hy').2
  have hg := (hc.contDiffAt (ho.mem_nhds hy)).differentiableAt one_ne_zero
  unfold F at ht
  erw [Barrier.scalarIsometry.toContinuousLinearMap.fderiv_comp_left hg,
    LinearIsometry.norm_toContinuousLinearMap_comp] at ht
  erw [norm_smul,Real.norm_of_nonneg (C.width.2.1 _ (hV.1.1 hy)).le,mul_one]
  exact ht

#print axioms restricted_family

end DefinableGradient.Visits.DiskWork
