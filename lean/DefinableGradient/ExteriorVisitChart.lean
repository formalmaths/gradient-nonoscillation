module

public import DefinableGradient.ExteriorVisitSmooth

/-! # The restricted tube and its image along the curve -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.WidthVisits
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits

variable (C : Data) {a : Point C.m → ℝ} {W O : Set (Point C.m)}
    {K : ℝ} {u : ℝ → Point C.k}

/-- Lemma 4.2 (lem:exterior-visits), the restricted tube after
eq:exterior-smooth. -/
def tube (W : Set (Point C.m)) := C.T ∩ (W ×ˢ univ)

/-- Lemma 4.2 (lem:exterior-visits). The restricted tube has definable
graph coordinates, is open and contains the zero section. -/
theorem tube_data (hm : 1 ≤ C.m) (hW : W ∈ C.baseFamily) (ho : IsOpen W) :
    tube C W ⊆ W ×ˢ univ ∧ IsOpen (tube C W) ∧
    C.S.DefSet ((fun z : Point C.m × Point C.k ↦ concatenate z.1 z.2) '' tube C W) ∧
    W ×ˢ {0} ⊆ tube C W := by
  refine ⟨inter_subset_right,C.tube.2.1.inter (ho.prod isOpen_univ),?_,
    fun z hz ↦ ⟨C.tube.2.2.2 ⟨hW.1 hz.1,hz.2⟩,hz.1,mem_univ _⟩⟩
  let cat := fun z : Point C.m × Point C.k ↦ concatenate z.1 z.2
  have h : Test C.S (fun z ↦ z ∈ cat '' C.T) := C.tube.2.2.1
  apply iff_test (Q := fun z ↦ z ∈ cat '' tube C W)
    (h.conj ((first C.m C.k).mem (dim C.m C.k).pos hm hW.2.1))
  intro z
  constructor
  · rintro ⟨⟨u,hu,rfl⟩,hw⟩
    simp only [cat,fstCoord_concat] at hw
    exact ⟨u,⟨hu,hw,trivial⟩,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨⟨u,hu.1,rfl⟩,by simp only [cat,fstCoord_concat]; exact hu.2.1⟩

/-- Lemma 4.2 (lem:exterior-visits). Openness of the image and the
exact preimage of the restriction along x. -/
theorem visits (ho : IsOpen W) :
    IsOpen (C.Φ '' tube C W) ∧
    C.𝓙 ∩ C.B ⁻¹' W = C.J ∩ C.x ⁻¹' (C.Φ '' tube C W) := by
  have he : C.Φ '' tube C W = C.V ∩ C.invΦ ⁻¹' tube C W := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨C.chart.2.2.1 hz.1,?_⟩
      rw [mem_preimage,C.chart.2.2.2.2.1 hz.1]
      exact hz
    · exact fun hy ↦ ⟨_,hy.2,C.chart.2.2.2.2.2 hy.1⟩
  rw [he]
  refine ⟨C.chart.2.1.continuousOn.isOpen_inter_preimage C.openV
    (C.tube.2.1.inter (ho.prod isOpen_univ)),?_⟩
  ext t
  constructor
  · rintro ⟨ht,hw⟩
    have hj : t ∈ C.J ∩ C.x ⁻¹' C.V := C.visits.2 ▸ ht
    refine ⟨hj.1,hj.2,?_⟩
    change C.invΦ (C.x t) ∈ tube C W
    rw [← (C.coords _ ht).2]
    exact ⟨(C.coords _ ht).1,hw,mem_univ _⟩
  · rintro ⟨ht,hv,ht'⟩
    have hj : t ∈ C.𝓙 := by rw [C.visits.2]; exact ⟨ht,hv⟩
    change C.invΦ (C.x t) ∈ tube C W at ht'
    rw [← (C.coords _ hj).2] at ht'
    exact ⟨hj,ht'.2.1⟩

#print axioms tube
#print axioms tube_data
#print axioms visits

end DefinableGradient.Excursions.WidthVisits
