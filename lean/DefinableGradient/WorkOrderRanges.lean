module

public import DefinableGradient.WorkOrderDensity

/-! # Order of the work bands and the cardinality of the complement -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

/-- Theorem 3.32 (nri:tilted:order, eq:work-ranges and
it:work-range-order). The whole complement consists exactly of
the exceptional values. All arguments include empty families. -/
theorem ranges {r s : ℕ} {A : Set ℝ} {α β : Fin r → ℝ} {g : Fin s → ℝ}
    {e : Fin r → ℝ → ℝ} (hp : Pieces A α β g)
    (he : ∀ i, BijOn (e i) (Ioo 0 1) (Ioo (α i) (β i))) :
    (∀ i, ∀ t ∈ Ioo 0 1, e i t ∈ A) ∧ (∀ j, g j ∈ A) ∧
    (A \ ⋃ i, e i '' Ioo 0 1).encard ≤ s ∧
    ∀ i j, i < j → ∀ t ∈ Ioo 0 1, ∀ u ∈ Ioo 0 1, e i t < e j u := by
  obtain ⟨_,hord,_,hgap,hA⟩ := hp
  rw [hA]
  refine ⟨fun i t ht ↦ Or.inl (mem_iUnion.mpr ⟨i,(he i).mapsTo ht⟩),
    fun j ↦ Or.inr ⟨j,rfl⟩,?_,?_⟩
  · have h : (⋃ i, e i '' Ioo 0 1) = ⋃ i, Ioo (α i) (β i) :=
      iUnion_congr fun i ↦ (he i).image_eq
    rw [h]
    have hr : ((⋃ i, Ioo (α i) (β i)) ∪ range g) \ ⋃ i, Ioo (α i) (β i) = range g := by
      ext E
      constructor
      · exact fun h ↦ h.1.resolve_left h.2
      · rintro ⟨i,rfl⟩
        exact ⟨Or.inr ⟨i,rfl⟩,hgap i⟩
    rw [hr,← image_univ]
    exact (encard_image_le _ _).trans_eq (by simp [ENat.card_eq_coe_fintype_card])
  · intro i j hij t ht u hu
    exact (((he i).mapsTo ht).2.trans_le (hord i j hij)).trans ((he j).mapsTo hu).1

#print axioms ranges

end DefinableGradient.Levels.WorkOrder
