module

public import DefinableGradient.WorkPrimitiveInterval

/-! # Summation over a finite family of disjoint intervals -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkPrimitive
open Matrix OMinimal Formula Minimum NormalChart

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-variation, eq:kernel-mass).
Add the component estimates. This applies both to the absolute vertical
derivative and to the lengths of components of a superlevel set. -/
theorem sum_components {A : Set ℝ} {F : ℝ → ℝ} {N : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (ho : IsOpen A) (hf : (connectedComponentIn A '' A).Finite)
    (hN : (connectedComponentIn A '' A).ncard ≤ N)
    (hi : ∀ J ∈ connectedComponentIn A '' A, IntegrableOn F J ∧ (∫ v in J, F v) ≤ C) :
    IntegrableOn F A ∧ (∫ v in A, F v) ≤ N * C := by
  let P := connectedComponentIn A '' A
  have hu : (⋃ J ∈ P, id J) = A := by
    refine Subset.antisymm (iUnion₂_subset ?_) (fun x hx ↦ ?_)
    · rintro _ ⟨x,_,rfl⟩
      exact connectedComponentIn_subset _ _
    · exact mem_biUnion (mem_image_of_mem _ hx) (mem_connectedComponentIn hx)
  have hd : P.PairwiseDisjoint id := by
    rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ hxy
    exact disjoint_left.mpr fun _ hx hy ↦
      hxy ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm)
  have hm (J) (hJ : J ∈ hf.toFinset) : MeasurableSet (id J) := by
    obtain ⟨_,_,rfl⟩ := hf.mem_toFinset.mp hJ
    exact ho.connectedComponentIn.measurableSet
  rw [← hu]
  refine ⟨(integrableOn_finite_biUnion hf).mpr fun i h ↦ (hi i h).1,?_⟩
  have he : (⋃ J ∈ P, id J) = ⋃ J ∈ hf.toFinset, id J := by simp [P]
  rw [he,integral_biUnion_finset hf.toFinset hm
    (by rw [hf.coe_toFinset]; exact hd) (fun J h ↦ (hi J (hf.mem_toFinset.mp h)).1)]
  calc
    _ ≤ ∑ _J ∈ hf.toFinset, C :=
      Finset.sum_le_sum (fun J h ↦ (hi J (hf.mem_toFinset.mp h)).2)
    _ = (P.ncard : ℝ) * C := by rw [ncard_eq_toFinset_card P hf]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hC

#print axioms sum_components

end DefinableGradient.Levels.WorkPrimitive
