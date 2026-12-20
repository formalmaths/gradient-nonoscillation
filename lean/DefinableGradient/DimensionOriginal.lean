module

public import DefinableGradient.DimensionOriginalFacts

/-! # Avoidance of walls by constancy on every block -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Boundary
open OMinimal Time Blocks

/-- Lemma 2.30 (lem:complete). On every block of D,
the indicator is constant. This includes a one-point block. -/
theorem same_indicator {m : ℕ} {E : Set (Point m)} {I K : Set ℝ} {u : ℝ → Point m}
    (hc : ContinuousOn u I) (hk : IsBlock (I \ u ⁻¹' frontier E) K)
    (hs : K ⊆ I \ u ⁻¹' frontier E) {s t : ℝ} (h : s ∈ K) (h' : t ∈ K) :
    u s ∈ E ↔ u t ∈ E := by
  obtain ⟨a, _, b, _, _, rfl⟩ := hk
  have hcon := isPreconnected_Icc.image u (hc.mono (hs.trans sdiff_subset))
  have hcov : u '' Icc a b ⊆ interior E ∪ interior Eᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact image_subset_iff.mpr fun _ hr ↦ (hs hr).2
  have hdis : Disjoint (interior E) (interior Eᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  rcases hcon.subset_or_subset isOpen_interior isOpen_interior hdis hcov with ha|ha
  · exact iff_of_true (interior_subset (ha (mem_image_of_mem _ h)))
      (interior_subset (ha (mem_image_of_mem _ h')))
  · exact iff_of_false (interior_subset (ha (mem_image_of_mem _ h)))
      (interior_subset (ha (mem_image_of_mem _ h')))

/-- Lemma 2.30 (lem:complete). Apply the dimension
theorem, exclude the frontier and all definable sets of smaller dimension,
then use eq:wall-visits to contradict constancy on an actual block. -/
theorem avoidance_original : AvoidanceStatement := by
  intro S m I F u hf hc hv ha E he
  obtain ⟨hfr, _⟩ := dimension_original S m E he
  let D := I \ u ⁻¹' frontier E
  let G := I ∩ u ⁻¹' E
  have hD : D ∈ F := avoid_closed hf ha isClosed_frontier (OMinimal.frontier_def he) hfr
  have avoid (V : Set (Point m)) (hd : S.DefSet V) (hlt : dimension V < (m : EReal)) :
      I \ (I ∩ u ⁻¹' V) ∈ F := by
    have h := avoid_closed hf ha isClosed_closure (OMinimal.closure_def hd)
      ((dimension_original S m V hd).2.trans_lt hlt)
    exact hf.upward h (fun _ hx ↦ ⟨hx.1, fun hy ↦ hx.2 (subset_closure hy.2)⟩) sdiff_subset
  have hblock (K : Set ℝ) (hk : IsBlock D K) (hs : K ⊆ D) (s t : ℝ)
      (h : s ∈ K) (h' : t ∈ K) : u s ∈ E ↔ u t ∈ E :=
    same_indicator hc hk hs h h'
  refine ⟨?_, avoid E he⟩
  by_contra! hn
  obtain ⟨s, hs, t, ht, hst, hsub, hg, htg⟩ := hv D hD G inter_subset_left hn.1 hn.2
  have hk : IsBlock D (Icc s t) := ⟨s, hs, t, ht, hst.le, rfl⟩
  exact htg.2 ⟨htg.1, (hblock _ hk hsub s t (left_mem_Icc.mpr hst.le)
    (right_mem_Icc.mpr hst.le)).mp hg.2⟩

#print AvoidanceStatement
#check @avoidance_original
#print axioms same_indicator
#print axioms avoidance_original

end DefinableGradient.Boundary
