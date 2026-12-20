module

public import DefinableGradient.BandCellsStripDef

/-! # Cylindrical cells in the original coordinate order -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart Cover

open ScalarCounts Blocks

variable {S : OMinimal} {d q : ℕ} {ι : Type}
  {U : Set (Point d)} {A : ι → Set (Point (d + 1))} {h : Fin q → Point d → ℝ}

/-- Lemma 3.24 (lem:band-cells). Recursive C² cells used for the
cylindrical decomposition. A section is a graph. A strip has the two
adjacent heights as endpoints whenever they exist. -/
inductive Cylinder (S : OMinimal) : {d : ℕ} → Set (Point d) → Prop where
  | point : Cylinder S (univ : Set (Point 0))
  | sectionCell {d q : ℕ} {U : Set (Point d)} {h : Fin q → Point d → ℝ}
      (base : Cylinder S U) (hd : ∀ i, S.DefScalar univ (h i))
      (hs : ∀ i, ContDiffOn ℝ 2 (h i) U)
      (ho : ∀ x ∈ U, StrictMono (fun i ↦ h i x)) (j : Fin q) :
      Cylinder S (stackSection U h j)
  | stripCell {d q : ℕ} {U : Set (Point d)} {h : Fin q → Point d → ℝ}
      (base : Cylinder S U) (hd : ∀ i, S.DefScalar univ (h i))
      (hs : ∀ i, ContDiffOn ℝ 2 (h i) U)
      (ho : ∀ x ∈ U, StrictMono (fun i ↦ h i x)) (k : Fin (q + 1)) :
      Cylinder S (stackBand U h k)

/-- Lemma 3.24 (lem:band-cells). The partition into cylinders over
the base before cutting in the last coordinate. -/
theorem over_bases {F : Set (Set (Point d))} (hp : IsPartition univ F) :
    IsPartition univ ((fun V ↦ fstCoord d 1 ⁻¹' V) '' F) := by
  constructor
  · rintro _ ⟨V,hv,rfl⟩
    obtain ⟨x,hx⟩ := (hp.1 V hv).2
    exact ⟨subset_univ _,concatenate x 0,by rwa [mem_preimage,fstCoord_concat]⟩
  · intro z _
    obtain ⟨V,⟨hv,hz⟩,hu⟩ := hp.2 (fstCoord d 1 z) (mem_univ _)
    refine ⟨_,⟨mem_image_of_mem _ hv,hz⟩,?_⟩
    rintro _ ⟨⟨W,hw,rfl⟩,hz⟩
    rw [hu W ⟨hw,hz⟩]

/-- Lemma 3.24 (lem:band-cells). Lift a compatible stack over a C²
base cell and retain definability and compatibility for every test. -/
theorem cylinder_step (hu : S.DefSet U) (hne : U.Nonempty) (hc : Cylinder S U)
    (hh : ∀ i, S.DefScalar univ (h i)) (hs : ∀ i, ContDiffOn ℝ 2 (h i) U)
    (ho : ∀ x ∈ U, StrictMono (fun i ↦ h i x)) (ha : ∀ i, StackCompatible U h (A i)) :
    ∃ F : Set (Set (Point (d + 1))), F.Finite ∧ IsPartition (fstCoord d 1 ⁻¹' U) F ∧
      ∀ W ∈ F, S.DefSet W ∧ Cylinder S W ∧ ∀ i, W ⊆ A i ∨ Disjoint W (A i) := by
  obtain ⟨F,hF,hp,ht⟩ := stack_cells ho
  refine ⟨F,hF,hp,?_⟩
  intro W hw
  rcases ht W hw with ⟨j,rfl⟩|⟨k,rfl⟩
  · exact ⟨scalar_on_base (hh j) hu,.sectionCell hc hh hs ho j,fun i ↦ (ha i).1 j⟩
  · exact ⟨strip_def hu hne hh k,.stripCell hc hh hs ho k,fun i ↦ (ha i).2 k⟩

#print axioms Cylinder
#print axioms over_bases
#print axioms cylinder_step

end DefinableGradient.Levels.BandCells
