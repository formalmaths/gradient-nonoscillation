module

public import DefinableGradient.VisitCostOriginal
public import DefinableGradient.Transfer
public import DefinableGradient.RowsHorizontal
public import DefinableGradient.NoReturnField

/-! # Observation times and physical domain -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.Toll
open Matrix OMinimal Formula Minimum Time NormalChart

variable (C : DiskVisits) {p : ℕ+} {R τ : ℝ} {E : Set (Point C.m)}
  {l : Point C.m → Point p} {F : ℝ → ℝ}

/-- Proposition 3.40 (nri:glorder:toll), the domain V₀ in physical coordinates. -/
def region (E : Set (Point C.m)) := C.Ω ∩ C.Λ '' (E ×ˢ C.D)

/-- Proposition 3.40 (nri:glorder:toll), the inverse base-coordinate map π. -/
def proj (x : Point (dim C.m C.k)) := (C.invΛ x).1

/-- Proposition 3.40 (nri:glorder:toll), the open observation time set O. -/
def times (E : Set (Point C.m)) := C.times ∩ C.y ⁻¹' E

/-- Proposition 3.40 (nri:glorder:toll). Express the restricted image by
the inverse test on the open image of the full disk. -/
theorem region_data (ho : IsOpen E) (hs : E ⊆ C.W) :
    IsOpen (region C E) ∧ MapsTo (proj C) (region C E) E ∧
    ContDiffOn ℝ 2 (proj C) (region C E) := by
  let U := C.Λ '' (C.W ×ˢ C.D)
  have he : C.Λ '' (E ×ˢ C.D) = U ∩ proj C ⁻¹' E := by
    ext x
    constructor
    · rintro ⟨w,hw,rfl⟩
      have h : w ∈ C.W ×ˢ C.D := ⟨hs hw.1,hw.2⟩
      exact ⟨mem_image_of_mem _ h,by rw [mem_preimage,proj,C.inverse.2.1 h]; exact hw.1⟩
    · rintro ⟨⟨w,hw,rfl⟩,hx⟩
      rw [mem_preimage,proj,C.inverse.2.1 hw] at hx
      exact ⟨w,⟨hx,hw.2⟩,rfl⟩
  have hc : ContDiffOn ℝ 2 (proj C) U := C.inverse.2.2.2.fst
  rw [region,he]
  exact ⟨C.flow.openDomain.inter (hc.continuousOn.isOpen_inter_preimage C.images.2 ho),
    fun _ h ↦ h.2.2,hc.mono (inter_subset_right.trans inter_subset_left)⟩

/-- Proposition 3.40 (nri:glorder:toll). Use 3.39(i) and the inverse
coordinates on visits to restrict the observation and velocity. -/
theorem times_data (ho : IsOpen E) (hl : ContDiffOn ℝ 1 l E) :
    IsOpen (times C E) ∧ times C E ⊆ C.𝓙 ∧
    ContDiffOn ℝ 1 (l ∘ C.y) (times C E) ∧ ContDiffOn ℝ 1 C.z (times C E) ∧
    MapsTo C.x (times C E) (region C E) ∧ EqOn C.y (proj C ∘ C.x) (times C E) := by
  obtain ⟨ht,hs,h⟩ := disk_open C
  refine ⟨h.fst.continuousOn.isOpen_inter_preimage ht ho,
    inter_subset_left.trans hs,hl.comp (h.fst.mono inter_subset_left) (fun _ h ↦ h.2),
    h.snd.mono inter_subset_left,?_,?_⟩
  · intro t h
    exact ⟨C.flow.range (C.time.domain C.visits.1 (hs h.1)),
      (C.y t,C.z t),⟨h.2,(C.coordinates t h.1).1.2⟩,(disk_identities C t h.1).1⟩
  · exact fun t ht ↦ congrArg Prod.fst (C.coordinates t ht.1).2

#print axioms region
#print axioms proj
#print axioms times
#print axioms region_data
#print axioms times_data

end DefinableGradient.Visits.Toll
