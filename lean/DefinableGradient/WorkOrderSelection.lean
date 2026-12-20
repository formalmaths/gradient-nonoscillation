module

public import DefinableGradient.EnergyBandsOriginal
public import DefinableGradient.WorkPrimitiveRows

/-! # Choosing the full-level bands in the complete family -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Comparison) {V W : Set (Point C.m)} {M : ℝ} {r s : ℕ}

/-- Theorem 3.32 (nri:tilted:order, eq:work-pieces). Choose one of
the open sets of Lemma 3.25. Their union belongs to the complete
family since the complementary set has smaller dimension. -/
theorem select_bands : ∃ V ∈ C.T, Bands C.toProfile V := by
  obtain ⟨F,hF,hd,_,h⟩ := bands_original C.toProfile
  have : Finite F := hF.to_subtype
  have hd' : C.S.DefSet (⋃₀ F) := by
    apply iff_test (Test.ex (fun i : F ↦ fun x ↦ x ∈ i.val) (fun i ↦ (h _ i.property).2.2.1))
    exact fun _ ↦ ⟨fun ⟨i,hi⟩ ↦ ⟨_,i.property,hi⟩,fun ⟨_,hi,hx⟩ ↦ ⟨⟨_,hi⟩,hx⟩⟩
  have hs : ⋃₀ F ⊆ C.U := sUnion_subset fun V hv ↦ (h V hv).1
  have hT := (C.family.choice _ hs hd').resolve_right fun hc ↦ hd.ne (C.family.full _ hc)
  obtain ⟨i,hi⟩ := Rows.finite_case C.family hT (A := fun i : F ↦ i.val)
    (fun i ↦ (h _ i.property).1) (fun i ↦ (h _ i.property).2.2.1)
    (fun _ ⟨_,hv,hx⟩ ↦ ⟨⟨_,hv⟩,hx⟩)
  exact ⟨_,hi,(h _ i.property).2⟩

/-- Theorem 3.32 (nri:tilted:order, eq:work-position-rows).
Restriction of the complete open family to the chosen base. -/
theorem family_on (hv : V ∈ C.T) (ho : IsOpen V) :
    CompleteOpenFamily (m := C.m) C.S V {E ∈ C.T | E ⊆ V} := by
  exact WorkPrimitive.restricted C.family hv ho

/-- Theorem 3.32 (nri:tilted:order). Take a common open member
for any finite number of restrictions, including an empty index set. -/
theorem common {ι : Type} [Finite ι] (hv : V ∈ C.T) (ho : IsOpen V)
    {A : ι → Set (Point C.m)} (h : ∀ i, A i ∈ C.T) :
    ∃ W ∈ C.T, IsOpen W ∧ W ⊆ V ∧ ∀ i, W ⊆ A i := by
  classical
  have haux (F : Finset ι) : ∃ W ∈ C.T, IsOpen W ∧ W ⊆ V ∧ ∀ i ∈ F, W ⊆ A i := by
    induction F using Finset.induction_on with
    | empty => exact ⟨V,hv,ho,Subset.rfl,by simp⟩
    | @insert i F _ ih =>
      obtain ⟨W,hw,hwo,hs,hi⟩ := ih
      refine ⟨W ∩ interior (A i),C.family.inter_mem hw (C.family.interior_mem (h i)),
        hwo.inter isOpen_interior,inter_subset_left.trans hs,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact inter_subset_right.trans interior_subset
      · exact inter_subset_left.trans (hi j hj)
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨W,hw,hwo,hs,hi⟩ := haux Finset.univ
  exact ⟨W,hw,hwo,hs,fun i ↦ hi i (Finset.mem_univ _)⟩

#print axioms select_bands
#print axioms family_on
#print axioms common

end DefinableGradient.Levels.WorkOrder
