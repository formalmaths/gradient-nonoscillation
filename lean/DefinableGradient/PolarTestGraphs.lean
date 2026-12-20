module

public import DefinableGradient.PolarTestBoth

/-! # Excluding each positive graph from the polar slab -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.PolarTests
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits FrameWeighted

variable (C : Data) {W O : Set (Point C.m)} {a : Point C.m → ℝ}
    {R p τ : ℝ} {t : ℝ} {b : Point C.m}

/-- Lemma 4.4 (lem:polar-type, eq:polar-graph-free). Extend a
positive scalar graph to a width on the whole base by one. -/
theorem extend {σ : Point C.m → ℝ} (hs : O ⊆ C.U) (hd : C.S.DefSet O)
    (hσ : Barrier.Positive C.S O σ) : ∃ a ∈ C.widths, EqOn a σ O := by
  classical
  let a := fun y ↦ if y ∈ O then σ y else 1
  have he : EqOn a σ O := fun _ h ↦ ite_eq_left h
  refine ⟨a,⟨?_,?_⟩,he⟩
  · intro y _
    unfold a
    split
    · exact hσ.2.2 _ (by assumption)
    · exact zero_lt_one
  · have aux {m : ℕ} (hm : m = 0) {U : Set (Point m)} (f : Point m → Point 1) :
        C.S.DefMap U f := by
      subst m
      exact RankAux.point_def _ _ _
    rcases Nat.eq_zero_or_pos C.m with hm|hm
    · exact aux hm (singletonCoord ∘ a)
    have h := (ScalarCounts.value_test (Nat.succ_pos _) hσ.1 (first C.m 1)
      (second C.m 1 0)).disj (((first C.m 1).mem (Nat.succ_pos _) hm
        (C.S.difference C.base.2 hd)).conj ((second C.m 1 0).eq (Formula.const 1) C.S))
    apply scalar_of_test
    apply iff_test h
    intro z
    constructor
    · rintro (⟨hx,h⟩|⟨hx,h⟩)
      · exact ⟨hs hx,h.trans (he hx).symm⟩
      · exact ⟨hx.1,h.trans (ite_eq_right hx.2).symm⟩
    · rintro ⟨hx,h⟩
      by_cases hv : fstCoord C.m 1 z ∈ O
      · exact Or.inl ⟨hv,h.trans (he hv)⟩
      · exact Or.inr ⟨⟨hx,hv⟩,h.trans (ite_eq_right hv)⟩

/-- Lemma 4.4 (lem:polar-type, eq:polar-graph-free). The exterior
cut decision is uniform in the threshold, so one of the two strict
inequalities holds over all points of all selected balls. -/
theorem graph_free (hw : W ∈ C.baseFamily) (ho : IsOpen W)
    (hd : C.S.DefScalar W a) (hc : ContDiffOn ℝ 1 a W)
    (ha : ∀ y ∈ W, 0 < a y) (hR : 1 < R) :
    ∃ G ∈ C.exterior, G ⊆ C.positiveTimes ∩ C.B ⁻¹' W ∧ (∀ t ∈ G, ball C t R ⊆ W) ∧
    ((∀ t ∈ G, ∀ b ∈ ball C t R, a b < C.ρ t / R) ∨
      (∀ t ∈ G, ∀ b ∈ ball C t R, R * C.ρ t < a b)) := by
  obtain ⟨f,hf,he⟩ := extend C hw.1 hw.2.1 ⟨hd,hc.continuousOn,ha⟩
  let α := (4 * (C.m + 1 : ℝ) * R^2)⁻¹
  let ζ := 2*R + 2*(C.m + 1 : ℝ)*R^2
  have hr := zero_lt_one.trans hR
  have hα : 0 < α := by unfold α; positivity
  have hζ : 0 < ζ := by unfold ζ; positivity
  obtain ⟨A,hA,hs,h⟩ := both C hw ho hd hc ha hR
  have hB : A ⊆ C.positiveTimes ∩ C.B ⁻¹' W :=
    fun _ ht ↦ ⟨hs ht,(h _ ht).1 (Metric.mem_closedBall_self (mul_nonneg hr.le
      (le_of_lt (show 0 < C.ρ _ from (hs ht).2))))⟩
  have ht := (exterior_original C).1.1
  rcases (exterior_original C).2.1 f hf with hl|hh
  · refine ⟨_,ht.inter hA (hl _ (inv_pos.mpr hα)),inter_subset_left.trans hB,
      fun _ h' ↦ (h _ h'.1).1,.inl ?_⟩
    intro t h' b hb
    apply ((h t h'.1).2 b hb).1
    rw [← he (hB h'.1).2]
    exact (inv_mul_le_iff₀ hα).mp h'.2.2
  · refine ⟨_,ht.inter hA (hh _ (inv_pos.mpr hζ)),inter_subset_left.trans hB,
      fun _ h' ↦ (h _ h'.1).1,.inr ?_⟩
    intro t h' b hb
    apply ((h t h'.1).2 b hb).2
    rw [← he (hB h'.1).2]
    exact le_of_not_ge (fun hle ↦ h'.2.2 ⟨(hs h'.1).1,(inv_mul_le_iff₀ hζ).mpr hle⟩)

#print axioms extend
#print axioms graph_free

end DefinableGradient.Excursions.PolarTests
