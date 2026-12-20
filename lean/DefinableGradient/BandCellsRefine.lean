module

public import DefinableGradient.BandCellsDecomposition

/-! # Cylindrical refinement for the second decomposition of the base -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart Cover

open ScalarCounts Blocks

variable {d : ℕ} {S : OMinimal} {U : Set (Point d)}

/-- Lemma 3.24 (lem:band-cells). Refine a finite definable partition
by cylindrical cells in the prescribed coordinate order. Every refined
part is contained in some original part. -/
theorem cylindrical_refinement {F : Set (Set (Point d))} (hf : F.Finite)
    (hp : IsPartition U F) (hd : ∀ V ∈ F, S.DefSet V) :
    ∃ G : Set (Set (Point d)), G.Finite ∧ IsPartition U G ∧
      ∀ W ∈ G, S.DefSet W ∧ Cylinder S W ∧ ∃ V ∈ F, W ⊆ V := by
  have : Finite F := hf.to_subtype
  obtain ⟨H,hH,hpH,h⟩ := cylindrical_partition S d (fun V : F ↦ V.val)
    (fun V ↦ hd V V.property)
  let G := {W ∈ H | ∃ V ∈ F, W ⊆ V}
  refine ⟨G,hH.subset (sep_subset _ _),⟨?_,?_⟩,?_⟩
  · rintro W ⟨hw,V,hv,hs⟩
    exact ⟨hs.trans (hp.1 V hv).1,(hpH.1 W hw).2⟩
  · intro x hx
    obtain ⟨W,⟨hw,hxw⟩,hu⟩ := hpH.2 x (mem_univ _)
    obtain ⟨V,⟨hv,hxv⟩,_⟩ := hp.2 x hx
    have hs : W ⊆ V := ((h W hw).2.2 ⟨V,hv⟩).resolve_right
      (fun h ↦ disjoint_left.mp h hxw hxv)
    exact ⟨W,⟨⟨hw,V,hv,hs⟩,hxw⟩,fun B hb ↦ hu B ⟨hb.1.1,hb.2⟩⟩
  · exact fun W hw ↦ ⟨(h W hw.1).1,(h W hw.1).2.1,hw.2⟩

/-- Lemma 3.24 (lem:band-cells), second cylindrical decomposition
for any finite number of definable trace maps. -/
theorem trace_partition {n : ℕ} {ι : Type} [Finite ι]
    (hn : 0 < n) (hu : S.DefSet U) {f : ι → Point d → Point n}
    (hf : ∀ i, S.DefMap U (f i)) :
    ∃ G : Set (Set (Point d)), G.Finite ∧ IsPartition U G ∧
      ∀ W ∈ G, S.DefSet W ∧ Cylinder S W ∧ ∀ i, ContDiffOn ℝ 2 (f i) W := by
  obtain ⟨F,hF,hp,h⟩ := smooth_partition hn hu hf
  obtain ⟨G,hG,hg,hc⟩ := cylindrical_refinement hF hp (fun V hV ↦ (h V hV).1)
  refine ⟨G,hG,hg,?_⟩
  intro W hw
  obtain ⟨hd,hc,V,hv,hs⟩ := hc W hw
  exact ⟨hd,hc,fun i ↦ ((h V hv).2 i).mono hs⟩

#print axioms cylindrical_refinement
#print axioms trace_partition

end DefinableGradient.Levels.BandCells
