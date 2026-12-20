module

public import DefinableGradient.FiberDomainSection
public import DefinableGradient.ScalarBaseCell
public import DefinableGradient.ScalarCylinders
public import DefinableGradient.CoverExceptional

/-! # Smooth base cells and positive cylindrical bands -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Unary
open Formula OMinimal Minimum Generic Cover ScalarCounts
variable {S : OMinimal} {m k : ℕ} {U : Set (Point m)} {f : Point m → Point k}
    {g : Point m → ℝ}

/-- Lemma 2.53 (nri:s2:diff), generic C¹ regularity of the base map,
including the zero-dimensional base. -/
theorem regular_base_map (hk : 0 < k) (ho : IsOpen U) (hd : S.DefSet U)
    (hf : S.DefMap U f) : ∃ V, Good S U V ∧ ContDiffOn ℝ 1 f V := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨U, ⟨Subset.rfl,ho,hd,subset_closure⟩, ?_⟩
    exact (contDiffOn_const (c := f 0)).congr fun x _ ↦ congrArg f (Subsingleton.elim x 0)
  · exact NormalChart.FrameSmooth.smooth hm hk ho hd hf 1

/-- Lemma 2.53 (nri:s2:diff), generic C¹ regularity of the first
positive section, including a section over a point. -/
theorem regular_ceiling (ho : IsOpen U) (hd : S.DefSet U) (hg : S.DefScalar univ g) :
    ∃ V, Good S U V ∧ ContDiffOn ℝ 1 g V := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨U, ⟨Subset.rfl,ho,hd,subset_closure⟩, ?_⟩
    exact (contDiffOn_const (c := g 0)).congr fun x _ ↦ congrArg g (Subsingleton.elim x 0)
  · exact Generic.scalar_smooth hm ho hd (scalar_on_base hg hd) 1

/-- Lemma 2.53 (nri:s2:diff), choose the union of the full-dimensional
open base cells, retaining a dense open definable subset. -/
theorem regular_base_cells (ho : IsOpen U) (hd : S.DefSet U) :
    ∃ T : Set (Set (Point m)), T.Finite ∧
      (∀ C ∈ T, C ⊆ U ∧ S.DefSet C ∧ IsOpen C ∧ OpenCellShape S C) ∧
      Good S U (⋃₀ T) := by
  obtain ⟨T,hT,hC,hden⟩ := open_base_cells S m U hd ho
  let _ := hT.to_subtype
  have hdef : Test S (fun x ↦ ∃ C : T, x ∈ C.val) :=
    Test.ex (fun C : T ↦ fun x ↦ x ∈ C.val) (fun C ↦ (hC _ C.property).2.1)
  exact ⟨T,hT,hC,sUnion_subset fun C h ↦ (hC C h).1,
    isOpen_sUnion fun C h ↦ (hC C h).2.2.1, iff_test hdef (fun x ↦ by simp),hden⟩

/-- Lemma 2.53 (nri:s2:diff), definability of the positive strip over
any definable base, including the zero-dimensional convention. -/
theorem positive_band_def (hg : S.DefScalar U g) :
    S.DefSet (band U true true (fun _ ↦ 0) g) := by
  have hh : Test S (fun z : Point (m+1) ↦ ∃ y : ℝ,
      (fstCoord m 1 z ∈ U ∧ y = g (fstCoord m 1 z)) ∧ 0 < z (Fin.last m) ∧ z (Fin.last m) < y) := by
    apply exists_real (Nat.succ_pos m)
    exact (value_test (Nat.succ_pos _) hg ((first m 1).lift 1) (second (m+1) 1 0)).conj
      (((Formula.const 0).lt ((coord (Fin.last m)).lift 1) S).conj
        (((coord (Fin.last m)).lift 1).lt (second (m+1) 1 0) S))
  apply iff_test hh
  intro z
  refine Iff.trans ?_ (mem_band (z := z) (D := U) (a := true) (b := true) (f := fun _ ↦ 0)
    (g := g)).symm
  simp

#print axioms regular_base_map
#print axioms regular_ceiling
#print axioms regular_base_cells
#print axioms positive_band_def
end DefinableGradient.Unary
