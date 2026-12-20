module

public import DefinableGradient.FrameOriginalCells
public import DefinableGradient.BandCellsStripTopology
public import DefinableGradient.Family

/-! # A full-dimensional cell selected by the complete open type -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.NormalChart.FrameCells
open Time Formula Minimum OMinimal

open Levels.BandCells Cover Blocks ScalarCounts
variable {S : OMinimal} {m p : ℕ} {U : Set (Point m)}
    {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m}

/-- Lemma 2.46 (nri:s2:frame). A section or a strip over a thin
base has empty interior. All remaining cells are open. -/
theorem CellAt.open_or_thin (h : CellAt S p U) : IsOpen U ∨ interior U = ∅ := by
  induction h with
  | point => exact Or.inl isOpen_univ
  | sectionCell => exact Or.inr (thin_section _)
  | stripCell _ _ hs _ k ih =>
    rcases ih with ho | he
    · exact Or.inl (open_strip ho (fun i ↦ (hs i).continuousOn) k)
    · exact Or.inr (thin_strip he k)

#print axioms CellAt.open_or_thin

/-- Lemma 2.46 (nri:s2:frame). Decompose compatibly with all tests.
Completeness selects a cell. The dimension condition rules out
every cell with empty interior. -/
theorem select (p : ℕ) (ht : IsTimeFilter J 𝓓) (hb : CompleteOpenType S J 𝓓 J b)
    {ι : Type} [Finite ι] (A : ι → Set (Point m)) (ha : ∀ i, S.DefSet (A i)) :
    ∃ V, CellAt S p V ∧ IsOpen V ∧ S.DefSet V ∧ J ∩ b ⁻¹' V ∈ 𝓓 ∧
      ∀ i, V ⊆ A i ∨ Disjoint V (A i) := by
  obtain ⟨F,hF,hp,hc⟩ := partition p S m A ha
  have h : ∃ V ∈ F, J ∩ b ⁻¹' V ∈ 𝓓 := by
    by_contra! h
    classical
    let _ := hF.fintype
    have hav (V : F) := (hb V.val (hc _ V.property).1).1.resolve_left (h _ V.property)
    obtain ⟨T,hT,hs,hd⟩ := ht.restrictFinite ht.self_mem _ hav Finset.univ
    obtain ⟨t,hx⟩ := ne_empty_iff_nonempty.mp (show T ≠ ∅ from fun e ↦ ht.proper (e ▸ hT))
    obtain ⟨V,⟨hv,hxv⟩,_⟩ := hp.2 (b t) (mem_univ _)
    exact (hd ⟨V,hv⟩ (Finset.mem_univ _) hx).2 ⟨hs hx,hxv⟩
  obtain ⟨V,hv,hl⟩ := h
  obtain ⟨hd,hcell,hinc⟩ := hc _ hv
  refine ⟨V,hcell,?_,hd,hl,hinc⟩
  apply hcell.open_or_thin.resolve_right
  intro he
  have havoid := (hb _ hd).2 (Boundary.small_of_interior _ he)
  exact ht.proper (ht.upward (ht.inter hl havoid) (fun _ h ↦ (h.2.2 h.1).elim)
    (empty_subset _))

#print axioms select

/-- Lemma 2.46 (nri:s2:frame). The selected cell lies inside every
visited definable set with which it is compatible. -/
theorem included (ht : IsTimeFilter J 𝓓) {V : Set (Point m)}
    (hv : J ∩ b ⁻¹' V ∈ 𝓓) (hu : J ∩ b ⁻¹' U ∈ 𝓓)
    (h : V ⊆ U ∨ Disjoint V U) : V ⊆ U := by
  apply h.resolve_right
  intro hd
  obtain ⟨_,ha,hb⟩ := ne_empty_iff_nonempty.mp
    (show (J ∩ b ⁻¹' V) ∩ (J ∩ b ⁻¹' U) ≠ ∅ from fun e ↦ ht.proper (e ▸ ht.inter hv hu))
  exact disjoint_left.mp hd ha.2 hb.2

#print axioms included

end DefinableGradient.NormalChart.FrameCells
