module

public import DefinableGradient.VariationBoundary
public import DefinableGradient.BandCellsDecomposition

/-! # Time cells and the connectedness test -/

@[expose] public section
noncomputable section
namespace DefinableGradient

open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace Observations
open Blocks Annular

open OMinimal Formula Levels.BandCells ScalarCounts

/-- Corollary 8.5 (nri:variation). Pull a cylinder on the time line
back along the coordinate identification. The two cell constructors
reduce to a singleton and an interval, allowing either end to be infinite. -/
theorem time_convex {S : OMinimal} {W : Set (Point (0 + 1))} (hw : Cylinder S W) :
    Convex ℝ ((fun t ↦ concatenate (0 : Point 0) (singletonCoord t)) ⁻¹' W) := by
  have read (a b : ℝ) (x : Point 0)
      (h : concatenate (0 : Point 0) (singletonCoord a) = concatenate x (singletonCoord b)) :
      a = b := by
    have he := congrArg (last 0 1) h
    rw [last_concat, last_concat] at he
    exact congrArg (fun w : Point 1 ↦ w 0) he
  apply convex_iff_ordConnected.mpr
  cases hw with
  | sectionCell _ _ _ _ j =>
    constructor
    rintro a ⟨x, hx, ha⟩ b ⟨y, hy, hb⟩ t ⟨hat, htb⟩
    obtain rfl := Subsingleton.elim x y
    have he := (read a _ x ha.symm).trans (read b _ x hb.symm).symm
    rw [le_antisymm (htb.trans he.ge) hat]
    exact ⟨x, hx, ha⟩
  | stripCell _ _ _ _ k =>
    constructor
    rintro a ⟨x, hx, v, hv, ha⟩ b ⟨y, hy, w, hw, hb⟩ t ⟨hat, htb⟩
    obtain rfl := read a v x ha
    obtain rfl := read b w y hb
    obtain rfl := Subsingleton.elim x y
    refine ⟨x, hx, t, ⟨fun i hi ↦ (hv.1 i hi).trans_le hat,
      fun i hi ↦ htb.trans_lt (hw.2 i hi)⟩, ?_⟩
    rw [Subsingleton.elim x 0]

/-- Corollary 8.5 (nri:variation). On a convex set
off the frontier, membership is constant by connectedness. -/
theorem constant_off {A K : Set ℝ} (hc : Convex ℝ K) (h : Disjoint K (frontier A)) :
    K ⊆ A ∨ Disjoint K A := by
  have he : K ⊆ interior A ∪ (closure A)ᶜ := by
    intro t ht
    by_cases ha : t ∈ closure A
    · exact Or.inl (by_contra fun hn ↦ disjoint_left.mp h ht ⟨ha, hn⟩)
    · exact Or.inr ha
  rcases IsPreconnected.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
      (disjoint_left.mpr fun _ hi ho ↦ ho (subset_closure (interior_subset hi)))
      he hc.isPreconnected with hi|ho
  · exact Or.inl (hi.trans interior_subset)
  · exact Or.inr (disjoint_left.mpr fun _ hk ha ↦ ho hk (subset_closure ha))

#print axioms time_convex
#print axioms constant_off

end Observations

end DefinableGradient
