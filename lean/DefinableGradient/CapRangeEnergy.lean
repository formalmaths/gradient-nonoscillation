module

public import DefinableGradient.ComparisonOriginal
public import DefinableGradient.PolarOrderLevel
public import DefinableGradient.BandCellsPositions
public import DefinableGradient.BandCellsBounded
public import DefinableGradient.LevelChoiceEnergy

/-! # The attained energy range on a fixed cap -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Components
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar ExteriorOrder Levels.BandCells ScalarCounts WithLp
variable (D : CapData) {O : Set (Point (D.C.m + 1))} {y : Point (D.C.m + 1)}

/-- Lemma 5.2 (lem:cap-components, eq:cap-range). The fiber of the
distinguished parameter is exactly the energy range at the fixed cap. -/
theorem at_cap (hy : y ∈ D.C.polarDomain) (t : ℝ) :
    ((D.center,D.radius),y,t) ∈ D.attained ↔ t ∈ D.energies D.cap y :=
  ⟨fun h ↦ h.2.2,fun h ↦ ⟨⟨D.unit,D.size⟩,hy,h⟩⟩

/-- Lemma 5.2 (lem:cap-components). Joint attained range over the small cylinder. -/
def jointRange :=
  {x : Point (D.C.m + 1 + 1) | fstCoord (D.C.m + 1) 1 x ∈ smallDomain D.C ∧
    Formula.last (D.C.m + 1) 1 x 0 ∈ D.energies D.cap (fstCoord (D.C.m + 1) 1 x)}

/-- Lemma 5.2 (lem:cap-components). Intersect the energy graph of
4.7 with the fixed closed cap and project out the direction. -/
theorem range_def : D.C.S.DefSet (jointRange D) := by
  let m := D.C.m + 1
  let k := D.C.k.val
  let P := ExteriorOrder.level D.C D.L
  have h : Test D.C.S (fun x : Point (m+1) ↦ ∃ u : Point k,
      ((fstCoord m 1 x,u) ∈ P.DK ∧ D.L.f (fstCoord m 1 x,u) = Formula.last m 1 x 0) ∧
        ‖u - D.center‖^2 ≤ D.radius^2) := by
    apply exists_point (Nat.succ_pos _) D.C.k.pos
    have ht : Tuple (fun _ : Point (m+1+k) ↦ D.center) := fun i ↦ Formula.const _
    exact (Levels.Choice.level_test P (Nat.add_pos_right _ D.C.k.pos)
      ((first m 1).lift _) (second _ _) ((second m 1 0).lift _)).conj
        (((second _ _).sub ht).sq.le (Formula.const _) D.C.S)
  apply iff_test h
  intro x
  constructor
  · rintro ⟨u,⟨hu,he⟩,hd⟩
    exact ⟨hu.2.1,u,⟨⟨hu.2.2,(sq_le_sq₀ (norm_nonneg _) D.size.1.le).mp hd⟩,
      hu.1.1,hu.2.2⟩,he⟩
  · rintro ⟨hy,u,⟨⟨hs,hd⟩,hu⟩,he⟩
    exact ⟨u,⟨⟨⟨hu.1,hy,mem_univ _⟩,hy,hs⟩,he⟩,
      (sq_le_sq₀ (norm_nonneg _) D.size.1.le).mpr hd⟩

/-- Lemma 5.2 (lem:cap-components). The energy range is bounded even
when the set of admissible directions is not closed. -/
theorem range_bounded (y : Point (D.C.m + 1)) :
    Bornology.IsBounded (D.energies D.cap y) := by
  refine (Polar.Comparison.potential D.C D.L).2.subset ?_
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨(y,u),hu.2.1,rfl⟩

/-- Lemma 5.2 (lem:cap-components, eq:cap-cells). The fiber over y ∈ 𝒪. -/
theorem range_fiber (hy : y ∈ smallDomain D.C) (t : ℝ) :
    concatenate y (singletonCoord t) ∈ jointRange D ↔ t ∈ D.energies D.cap y := by
  simp only [jointRange,mem_ofPred_eq,fstCoord_concat,last_concat,hy,true_and]
  rfl

#print axioms at_cap
#print axioms jointRange
#print axioms range_def
#print axioms range_bounded
#print axioms range_fiber

end DefinableGradient.Bands.Components
