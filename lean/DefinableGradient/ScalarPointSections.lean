module
public import DefinableGradient.CoverOpenBandsFrontier
public import DefinableGradient.ScalarCollar
import Mathlib.Data.Finset.Sort

/-! # Cylindrical sections above the zero-dimensional base -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.ScalarCounts
open OMinimal Formula Minimum Generic

/-- Lemma 2.39 (lem:scalar-crossing), the cylindrical decomposition over
the point consists of ordered frontier points, the zero section, and the
intervals between successive points, with the two exterior intervals. -/
theorem ordered_point_sections {S : OMinimal} {A : Set (Point (0 + 1))}
    (hA : S.DefSet A) :
    ∃ (p : ℕ+) (h : Fin p → Point 0 → ℝ),
      (∀ i, S.DefScalar univ (h i)) ∧ (∀ i, ContDiffOn ℝ 1 (h i) univ) ∧
      ∀ x, StrictMono (fun i ↦ h i x) ∧ range (fun i ↦ h i x) =
        insert 0 (frontier {t : ℝ | concatenate x (singletonCoord t) ∈ A}) := by
  classical
  let B (x : Point 0) := {t : ℝ | concatenate x (singletonCoord t) ∈ A}
  have hd : Cover.ScalarFamily S B :=
    ((first 0 1).cat (coord (Fin.last 0)).single).mem one_pos one_pos hA
  let H := insert 0 (frontier (B 0))
  have hh : H.Finite := (hd.fiber_frontier_finite 0).insert 0
  let T := hh.toFinset
  have hT : T.Nonempty := ⟨0,hh.mem_toFinset.mpr (mem_insert _ _)⟩
  let p : ℕ+ := ⟨T.card,Finset.card_pos.mpr hT⟩
  let e : Fin p ↪o ℝ := T.orderEmbOfFin rfl
  refine ⟨p,fun i _ ↦ e i,?_,fun _ ↦ contDiffOn_const,?_⟩
  · intro i
    apply scalar_of_test
    exact (Test.true_test S _).conj ((second 0 1 0).eq (Formula.const (e i)) S)
  · intro x
    rw [Subsingleton.elim x 0]
    refine ⟨e.strictMono,?_⟩
    change range (T.orderEmbOfFin rfl) = H
    rw [Finset.range_orderEmbOfFin]
    exact hh.coe_toFinset

#print axioms ordered_point_sections

end DefinableGradient.ScalarCounts
