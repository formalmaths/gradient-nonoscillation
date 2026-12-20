module

public import DefinableGradient.VariationLine

/-! # Finite cylindrical refinement on the time line -/

@[expose] public section
noncomputable section
namespace DefinableGradient

open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace Observations
open Blocks Annular

open Levels.BandCells OMinimal

/-- Corollary 8.5 (nri:variation). The finite frontier
points are definable with parameters. Decompose the line compatibly with
their singletons and keep the nonempty traces on H. -/
theorem boundary_cells (S : OMinimal) {H : Set ℝ} (hH : Convex ℝ H)
    {ι : Type} [Finite ι] (A : ι → Set ℝ) (hf : ∀ i, (frontier (A i)).Finite) :
    ∃ P : Set (Set ℝ), P.Finite ∧ IsPartition H P ∧
      ∀ K ∈ P, Convex ℝ K ∧ ∀ i, K ⊆ A i ∨ Disjoint K (A i) := by
  let F := ⋃ i, frontier (A i)
  let : Finite F := (finite_iUnion hf).to_subtype
  let e := fun t ↦ concatenate (0 : Point 0) (singletonCoord t)
  have inj : Function.Injective e := by
    intro a b h
    have he := congrArg (Formula.last 0 1) h
    unfold e at he
    rw [Formula.last_concat, Formula.last_concat] at he
    exact congrArg (fun w : Point 1 ↦ w 0) he
  obtain ⟨D, hD, hp, hc⟩ := cylindrical_partition S 1 (fun u : F ↦ {e u.val})
    (fun _ ↦ S.defSingleton (n := 1) _)
  let R := fun W ↦ H ∩ e ⁻¹' W
  let P := R '' {W ∈ D | (R W).Nonempty}
  refine ⟨P, (hD.sep _).image _, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨W, hw, rfl⟩
    exact ⟨inter_subset_left, hw.2⟩
  · intro t ht
    obtain ⟨V, ⟨hv, het⟩, hu⟩ := hp.2 (e t) (mem_univ _)
    have htv : t ∈ R V := ⟨ht, het⟩
    refine ⟨R V, ⟨⟨V, ⟨hv, t, htv⟩, rfl⟩, htv⟩, ?_⟩
    rintro _ ⟨⟨W, hw, rfl⟩, htw⟩
    exact congrArg R (hu W ⟨hw.1, htw.2⟩)
  · rintro _ ⟨W, hw, rfl⟩
    obtain ⟨_, hcyl, hcomp⟩ := hc W hw.1
    have hcv : Convex ℝ (R W) := hH.inter (time_convex hcyl)
    refine ⟨hcv, ?_⟩
    intro i
    by_cases h : Disjoint (R W) (frontier (A i))
    · exact constant_off hcv h
    obtain ⟨u, hu, hf⟩ := not_disjoint_iff.mp h
    have huF : u ∈ F := mem_iUnion.mpr ⟨i, hf⟩
    have hw' : W ⊆ {e u} := (hcomp ⟨u, huF⟩).resolve_right
      (fun hn ↦ disjoint_left.mp hn hu.2 rfl)
    have he : ∀ v ∈ R W, v = u := fun _ hv ↦ inj (hw' hv.2)
    by_cases hi : u ∈ A i
    · exact Or.inl (fun v hv ↦ (he v hv).symm ▸ hi)
    · exact Or.inr (disjoint_left.mpr fun v hv ha ↦ hi (he v hv ▸ ha))

#print axioms boundary_cells

end Observations

end DefinableGradient
