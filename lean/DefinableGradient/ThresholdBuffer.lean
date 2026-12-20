module

public import DefinableGradient.PolarTestOriginal

/-! # The doubled threshold and the buffered cut -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.Threshold
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits FrameWeighted

variable (C : Data) {a : Point C.m → ℝ} {W : Set (Point C.m)}
    {O : Set (Point (C.m + 1))} {f : Point (C.m + 1) → ℝ}
    {D G : Set ℝ} {Δ : ℝ → ℝ}

/-- Lemma 4.5 (nri:glorder:transfer, eq:threshold-buffer).
Double an accessed generator and restrict its base to a smooth
cell. The zero generator already gives the full chart interval set. -/
theorem buffer (hD : D ∈ C.exterior) :
    ∃ a ∈ insert 0 C.accessed, ∃ G ∈ C.𝓓, ∃ W ∈ C.baseFamily, IsOpen W ∧
      ContDiffOn ℝ 1 a W ∧ G ⊆ C.𝓙 ∩ C.B ⁻¹' W ∧ G ∩ C.cut a (1/2) ⊆ D := by
  obtain ⟨_,b,hb,H,hH,hs⟩ := hD
  rcases mem_insert_iff.mp hb with rfl|hb
  · have hU : C.U ∈ C.baseFamily := by
      refine ⟨Subset.rfl,C.base.2,C.time.upward C.visits.1 ?_
        (inter_subset_left.trans (C.time.domain C.visits.1))⟩
      exact fun t ht ↦ ⟨ht,(C.tube.1 (C.coords t ht).1).1⟩
    refine ⟨0,mem_insert _ _,_,C.time.inter hH hU.2.2,_,hU,C.base.1,contDiffOn_const,
      inter_subset_right,?_⟩
    rw [C.cut_zero] at hs
    exact fun _ ht ↦ hs ⟨ht.1.1,ht.1.2.1⟩
  have ha := (exterior_original C).2.2.1 b hb 2 (by norm_num)
  obtain ⟨V,hv,ho,hc⟩ := Exterior.smooth C ha.1
  refine ⟨_,mem_insert_of_mem _ ha,_,C.time.inter hH hv.2.2,V,hv,ho,hc.of_le (by norm_num),
    inter_subset_right,?_⟩
  rintro t ⟨⟨ht,_⟩,ht',hle⟩
  refine hs ⟨ht,ht',?_⟩
  change 1/2 * (2 * b (C.B t)) ≤ C.ρ t at hle
  linarith

/-- Lemma 4.5 (nri:glorder:transfer). On the chart the unit cut
is the nonnegative locus of ξ. It lies in the buffered cut. -/
theorem cuts (ha : a ∈ insert 0 C.accessed) {t} (ht : t ∈ C.𝓙) :
    (t ∈ C.cut a 1 ↔ 0 ≤ C.ρ t - a (C.B t)) ∧
    (t ∈ C.cut a 1 → t ∈ C.cut a (1/2)) := by
  have h₀ : 0 ≤ a (C.B t) := by
    rcases mem_insert_iff.mp ha with rfl|ha
    · exact le_rfl
    exact (ha.1.1 _ (C.tube.1 (C.coords _ ht).1).1).le
  constructor
  · simp only [Data.cut,mem_ofPred_eq,ht,true_and,one_mul,sub_nonneg]
  exact fun h ↦ ⟨ht,by linarith [h.2]⟩

#print axioms buffer
#print axioms cuts

end DefinableGradient.Excursions.Threshold
