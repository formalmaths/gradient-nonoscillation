module

public import DefinableGradient.BandCellsRetain

/-! # Energy intervals with external parameters -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels
open Matrix OMinimal Formula Minimum NormalChart Cover

open BandCells WithLp

/-- Lemma 3.24 (lem:band-cells), energy intervals with external
parameters. The two cylindrical decompositions and
the endpoint construction precede the full-dimensional selection. -/
theorem band_cells_original : BandCellsStatement := by
  intro S p m k n hkn T U ht ho hu L _hsub hL f b hf hb hbd
  dsimp only
  intro hbounded
  obtain ⟨G,hG,hp,h⟩ := refined_lists hkn ht hu hL hf hb hbounded hbd
  obtain ⟨F,hF,hsep,hdim,hkeep⟩ := retain_cells ho hu hG hp
    (fun V hv ↦ ⟨(h V hv).1,(h V hv).2.1⟩)
  refine ⟨F,hF,hsep,hdim,?_⟩
  intro W hw
  obtain ⟨hs,hgW,hopen⟩ := hkeep W hw
  obtain ⟨hd,_,r,s,a,c,g,ε,l,u,hε,ha,hc,hg,hl,hu',hpieces,hgraph,hbands⟩ := h _ hgW
  let α := fun z : Point p × Point m ↦ (toLp 2 (fun i ↦ a i (joint z)) : Point r)
  let β := fun z : Point p × Point m ↦ (toLp 2 (fun i ↦ c i (joint z)) : Point r)
  let γ := fun z : Point p × Point m ↦ (toLp 2 (fun j ↦ g j (joint z)) : Point s)
  let low := fun (z : Point p × Point m) i ↦ l i (joint z)
  let high := fun (z : Point p × Point m) i ↦ u i (joint z)
  have hd' := Nat.add_pos_left p.pos m.val
  refine ⟨hs,hd,r,s,ε,α,β,γ,low,high,hε,?_,?_,?_,?_,?_,?_⟩
  · exact pair_graph (W := W) (a := fun x ↦ toLp 2 (fun i ↦ a i x))
      (array_def hd' hd (fun i ↦ ScalarCounts.scalar_on_base (ha i).1 hd))
  · exact pair_graph (W := W) (a := fun x ↦ toLp 2 (fun i ↦ c i x))
      (array_def hd' hd (fun i ↦ ScalarCounts.scalar_on_base (hc i).1 hd))
  · exact pair_graph (W := W) (a := fun x ↦ toLp 2 (fun i ↦ g i x))
      (array_def hd' hd (fun i ↦ ScalarCounts.scalar_on_base (hg i).1 hd))
  · exact pair_graph (traces_def hd' k.pos hd (fun i ↦ (hl i).1))
  · exact pair_graph (traces_def hd' k.pos hd (fun i ↦ (hu' i).1))
  intro t _
  have hW (y) (hy : y ∈ slice U W t) : (t,y) ∈ W := hy.2
  have hx (y) (hy : y ∈ slice U W t) : concatenate t y ∈ joint '' W :=
    mem_image_of_mem joint (hW y hy)
  have hα (i) := slice_regular t (ha i).2 hW
  have hβ (i) := slice_regular t (hc i).2 hW
  have hγ (j) := slice_regular t (hg j).2 hW
  refine ⟨hopen t,contDiffOn_euclidean.mpr hα,contDiffOn_euclidean.mpr hβ,
    contDiffOn_euclidean.mpr hγ,contDiffOn_pi.mpr (fun i ↦ slice_regular t (hl i).2 hW),
    contDiffOn_pi.mpr (fun i ↦ slice_regular t (hu' i).2 hW),?_,?_,?_⟩
  · intro y hy
    have he := hpieces _ (hx y hy)
    rw [fstCoord_concat,last_concat] at he
    exact he
  · intro j
    obtain ⟨B,hBf,he⟩ := hgraph j
    apply graph_section (hγ j) hBf
    intro y hy
    simpa only [fstCoord_concat,last_concat] using he _ (hx y hy)
  · intro i
    obtain ⟨⟨B,hB,hBf,he⟩,hlim⟩ := hbands i
    constructor
    · apply restrict_band (hopen t) (slice_def hu hd t) (hα i) (hβ i) hB hBf
      intro y hy E
      simpa only [fstCoord_concat,last_concat] using he _ (hx y hy) E
    · intro y hy
      have H := hlim _ (hx y hy)
      simp only [fstCoord_concat,last_concat] at H
      exact ⟨H.2.2,H.1,H.2.1⟩

#print axioms band_cells_original

end DefinableGradient.Levels
