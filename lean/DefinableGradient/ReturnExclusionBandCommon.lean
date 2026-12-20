module

public import DefinableGradient.ReturnExclusionAtlas
public import DefinableGradient.CapBounds

/-! # Common open bases for cap parameters and bands -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable (D : CapData) {ι : Type} [Finite ι] {U : Set (Point (D.C.m + 1))}
    {A : ι → Set (Point (D.C.m + 1))}

/-- Proposition 6.8 (prop:return, eq:return-traces and eq:return-band-end).
Common open member for all the restrictions to be made on the given
base, including when the set of band indices is empty. -/
theorem polar_intersection (hU : U ∈ D.C.polarFamily) (hu : IsOpen U)
    (hA : ∀ i, A i ∈ D.C.polarFamily) (ha : ∀ i, IsOpen (A i)) :
    U ∩ ⋂ i, A i ∈ D.C.polarFamily ∧ IsOpen (U ∩ ⋂ i, A i) := by
  classical
  have h (T : Finset ι) : U ∩ ⋂ i ∈ T, A i ∈ D.C.polarFamily := by
    induction T using Finset.induction_on with
    | empty => simpa using hU
    | insert i T _ ih =>
      have he : U ∩ ⋂ j ∈ insert i T, A j = A i ∩ (U ∩ ⋂ j ∈ T, A j) := by
        rw [Finset.set_biInter_insert,inter_left_comm]
      rw [he]
      exact (PolarTests.complete D.C).inter_mem (hA i) ih
  let : Fintype ι := Fintype.ofFinite ι
  exact ⟨by simpa using h Finset.univ,hu.inter (isOpen_iInter_of_finite ha)⟩

/-- Proposition 6.8 (prop:return, before eq:return-normalization).
The finite, nonempty cap cover admits the full prescribed intersection
O₁ as an open member, with no further restriction. -/
theorem cap_intersection [Nonempty ι] (hA : ∀ i, A i ∈ D.C.polarFamily)
    (ha : ∀ i, IsOpen (A i)) :
    (⋂ i, A i) ∈ D.C.polarFamily ∧ IsOpen (⋂ i, A i) ∧ ∀ i, (⋂ j, A j) ⊆ A i := by
  let i : ι := Classical.arbitrary ι
  have h := polar_intersection D (hA i) (ha i) hA ha
  rw [inter_eq_self_of_subset_right (iInter_subset A i)] at h
  exact ⟨h.1,h.2,iInter_subset A⟩

/-- Proposition 6.8 (prop:return, eq:return-normalization). Equip
Setting 5.1 with the actual cap as its distinguished parameter. -/
def bandCap {ν : Point D.C.k × ℝ} (hν : ν ∈ D.parameters) : CapData :=
  ⟨D.C,D.L,ν.1,ν.2,hν.1,hν.2⟩

#print axioms polar_intersection
#print axioms cap_intersection
#print axioms bandCap

end DefinableGradient.Polar.Exclusion
