module

public import DefinableGradient.BandCellsRefine
public import DefinableGradient.WidthRestriction
public import DefinableGradient.Family

/-! # Selection of open cylindrical cells along the normal chart -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Matrix OMinimal Formula Minimum Time Levels.BandCells

variable (C : Normal)

/-- Lemma 3.6(ii) (lem:width-restriction). Select a cell in a finite
definable partition using the complete open type of B. -/
theorem Normal.select_cell {U : Set (Point C.m)} (hu : C.𝓙 ∩ C.B ⁻¹' U ∈ C.𝓓)
    {F : Set (Set (Point C.m))} (hf : F.Finite) (hp : Blocks.IsPartition U F)
    (hd : ∀ V ∈ F, C.S.DefSet V) :
    ∃ V ∈ F, C.𝓙 ∩ C.B ⁻¹' V ∈ C.𝓓 := by
  by_contra! h
  have hav : ∀ G ⊆ F, G.Finite → C.J \ (C.𝓙 ∩ C.B ⁻¹' ⋃₀ G) ∈ C.𝓓 := by
    intro G hs hG
    induction G, hG using Set.Finite.induction_on with
    | empty =>
      simpa using C.time.upward C.visits.1 (C.time.domain C.visits.1) (Subset.refl _)
    | @insert V G _ _ ih =>
      have hv := hs (mem_insert V G)
      have h₁ := (C.complete V (hd V hv)).1.resolve_left (h V hv)
      have h₂ := ih (fun _ hx ↦ hs (mem_insert_of_mem _ hx))
      refine C.time.upward (C.time.inter h₁ h₂) ?_ sdiff_subset
      rintro t ⟨ht,ht'⟩
      refine ⟨ht.1,fun hh ↦ ?_⟩
      have he : C.B t ∈ ⋃₀ insert V G := hh.2
      rw [sUnion_insert] at he
      exact he.elim (fun hv ↦ ht.2 ⟨hh.1,hv⟩) (fun hg ↦ ht'.2 ⟨hh.1,hg⟩)
  apply C.time.proper
  refine C.time.upward (C.time.inter hu (hav F Subset.rfl hf)) ?_ (empty_subset _)
  rintro t ⟨ht,hn⟩
  obtain ⟨V,⟨hv,hx⟩,_⟩ := hp.2 _ ht.2
  exact (hn.2 ⟨ht.1,mem_sUnion.mpr ⟨V,hv,hx⟩⟩).elim

/-- Lemma 3.6(ii) (lem:width-restriction). The open part of a
selected cylindrical cell is still visited. The discarded part has
dimension strictly below m. -/
theorem Normal.open_trace (hm : 0 < C.m)
    {U : Set (Point C.m)} (hu : C.𝓙 ∩ C.B ⁻¹' U ∈ C.𝓓) (hd : C.S.DefSet U)
    {n : ℕ} (hn : 0 < n) {f : Point C.m → Point n} (hf : C.S.DefMap U f) :
    ∃ V ⊆ U, IsOpen V ∧ C.S.DefSet V ∧ C.𝓙 ∩ C.B ⁻¹' V ∈ C.𝓓 ∧ ContDiffOn ℝ 2 f V := by
  obtain ⟨F,hF,hp,hc⟩ :=
    trace_partition hn hd (f := fun _ : Unit ↦ f) (fun _ ↦ hf)
  obtain ⟨V,hv,h⟩ := C.select_cell hu hF hp (fun W hw ↦ (hc W hw).1)
  obtain ⟨hdV,_,hs⟩ := hc V hv
  have hi := C.S.interior_def hdV
  have hsmall := (C.complete _ (C.S.difference hdV hi)).2
    (dimension_diff_interior_lt (m := ⟨C.m,hm⟩) V)
  refine ⟨interior V,interior_subset.trans (hp.1 V hv).1,isOpen_interior,hi,?_,
    (hs ()).mono interior_subset⟩
  refine C.time.upward (C.time.inter h hsmall) ?_ (fun _ ht ↦ C.time.domain C.visits.1 ht.1)
  exact fun _ ht ↦ ⟨ht.1.1,by_contra (fun he ↦ ht.2.2 ⟨ht.1.1,ht.1.2,he⟩)⟩

#print axioms Normal.select_cell
#print axioms Normal.open_trace

end DefinableGradient.NormalChart
