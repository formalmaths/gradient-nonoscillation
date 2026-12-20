module

public import DefinableGradient.AtlasLevel

/-! # The exact fixed cap level and lexicographic uniqueness -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Atlas
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar ExteriorOrder Levels Levels.Choice WithLp
variable (D : CapData) {ν : Point D.C.k × ℝ}
variable {z : Point (D.C.m + 1) × ℝ}

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-range). Attainment is relative to
the intersection with the admissible directions. -/
theorem energy_iff (hν : ν ∈ D.parameters) :
    z ∈ (cap_level D hν).E ↔ (ν, z) ∈ D.attained := by
  constructor
  · rintro ⟨hy,u,hu,he⟩
    exact ⟨hν,hy,u,⟨hu.1,hu.2.1,hu.1.1⟩,he⟩
  · rintro ⟨_,hy,u,hu,he⟩
    exact ⟨hy,u,⟨hu.1,hu.2.1,hy,hu.1⟩,he⟩

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-level). Both constructions
take the closure of exactly the same set at fixed (ν,y,E). -/
theorem fiber_eq (hν : ν ∈ D.parameters) (z : Point (D.C.m + 1) × ℝ) :
    (cap_level D hν).fixed z = D.level ν z.1 z.2 := by
  apply congrArg closure
  ext r
  constructor
  · rintro ⟨_,u,hu,he,rfl⟩
    exact ⟨u,⟨⟨hu.1,hu.2.1,hu.1.1⟩,he⟩,rfl⟩
  · rintro ⟨u,⟨hu,he⟩,rfl⟩
    exact ⟨hu.1,u,⟨hu.1,hu.2.1,hu.2.1.1,hu.1⟩,he,rfl⟩

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-lex). At every attained level
the minimizer is unique including the tie-breaking coordinates. -/
theorem unique_at (hz : (ν, z) ∈ D.attained) :
    ∃! p ∈ D.level ν z.1 z.2, ∀ v ∈ D.level ν z.1 z.2,
      PairLe ((ambient D).F z.1 p) (triple p) ((ambient D).F z.1 v) (triple v) := by
  let C := cap_level D hz.1
  have he : z ∈ C.E := (energy_iff D hz.1).mpr hz
  rw [← fiber_eq D hz.1]
  obtain ⟨f,hf,_⟩ := level_choice_original C
  obtain ⟨v,hv⟩ := (fixed_properties C he).1
  have h (w) (hw : w ∈ C.fixed z) :=
    (lex_iff _ _ _ _).mp (hf.2.2 z he w hw).2
  have hp := (hf.2.2 z he v hv).1
  refine ⟨f z,⟨hp,h⟩,fun q hq ↦ ?_⟩
  have hh := pair_unique (hq.2 _ hp) (h q hq.1)
  exact (coordinates C.m C.k).symm.injective hh

#print axioms energy_iff
#print axioms fiber_eq
#print axioms unique_at

end DefinableGradient.Bands.Atlas
