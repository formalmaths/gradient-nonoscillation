module

public import DefinableGradient.ScalarSectionGraph
public import DefinableGradient.ScalarCylinders

/-! # The cell where the width is smooth and all velocity signs are fixed -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.ScalarCounts
open Time Formula Minimum

attribute [local instance] finite_side finite_sign

variable {S : OMinimal} {m : ℕ} {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m}
  {A : Set (Point (m + 1))} {Y : Point (m + 1) → Point (m + 1)} {α : Point m → ℝ}

/-- Lemma 2.39 (lem:scalar-crossing). Take a late open
cell subordinate to the graph of the common width and to the finitely many
sign-pattern fibers. On this cell the width agrees with one smooth section. -/
theorem width_on_cell (G : SignGraphs S J 𝓓 A b) (hY : S.DefMap univ Y)
    (ht : IsTimeFilter J 𝓓) (hb : CompleteOpenType S J 𝓓 J b) (ha : S.DefScalar G.U α) :
    ∃ V ⊆ G.U, IsOpen V ∧ S.DefSet V ∧ J ∩ b ⁻¹' V ∈ 𝓓 ∧ OpenCellShape S V ∧
      ContDiffOn ℝ 1 α V ∧ ∃ σ, ∀ u ∈ V, pattern G Y α u = σ := by
  let graph := (fun x ↦ concatenate x (singletonCoord (α x))) '' G.U
  have hdef : S.DefSet graph := ha
  obtain ⟨W,p,h,hdW,hoW,_,_,hlW,_,hC,ho,hc,_⟩ := compatible_cylinder ht hb hdef
  have hinter := ht.inter hlW G.late
  obtain ⟨t,htW,htG⟩ := ne_empty_iff_nonempty.mp
    (show (J ∩ b ⁻¹' W) ∩ (J ∩ b ⁻¹' G.U) ≠ ∅ from fun e ↦ ht.proper (e ▸ hinter))
  obtain ⟨i,hi⟩ := section_on_graph ho hc htW.2 htG.2
  have hwidth : ContDiffOn ℝ 1 α W := (hC i).congr fun x hx ↦ (hi x hx).symm
  obtain ⟨σ,hσ⟩ := fixed_color ht hb G.late (pattern_def G hY ha)
  let D := {u ∈ G.U | pattern G Y α u = σ}
  have hd : S.DefSet D := pattern_def G hY ha σ
  have hl : J ∩ b ⁻¹' interior D ∈ 𝓓 := by
    apply late_remove ht hb hd (S.interior_def hd) hσ
    exact eq_empty_iff_forall_notMem.mpr fun _ h ↦
      (interior_subset h).2 (interior_mono sdiff_subset h)
  have hboth : S.DefSet (W ∩ interior D) :=
    (show Test S (fun x ↦ x ∈ W) from hdW).conj (show Test S (fun x ↦ x ∈ interior D)
      from S.interior_def hd)
  have hlate : J ∩ b ⁻¹' (W ∩ interior D) ∈ 𝓓 := ht.upward (ht.inter hlW hl)
    (fun _ h ↦ ⟨h.1.1,h.1.2,h.2.2⟩) inter_subset_left
  obtain ⟨V,hV,hdefV,hopV,_,hcell,hlV⟩ :=
    late_base_cell ht hb hboth (hoW.inter isOpen_interior) hlate
  exact ⟨V,fun _ hx ↦ (interior_subset (hV hx).2).1,hopV,hdefV,hlV,hcell,
    hwidth.mono (hV.trans inter_subset_left),σ,fun _ hx ↦ (interior_subset (hV hx).2).2⟩

#print axioms width_on_cell

end DefinableGradient.ScalarCounts
