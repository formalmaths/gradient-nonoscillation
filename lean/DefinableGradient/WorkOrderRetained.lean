module

public import DefinableGradient.WorkOrderFTC

/-! # The retained time set and the moving-boundary terms -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable {r : ℕ} {s t δ x : ℝ} {ξ : Fin r → ℝ → ℝ} {T : Set ℝ}

/-- Theorem 3.32 (nri:tilted:order, eq:work-clipped).
The union of retained open-band times and exceptional graph times. -/
def retained (s t : ℝ) (ξ : Fin r → ℝ → ℝ) (T : Set ℝ) (δ : ℝ) : Set ℝ :=
  (⋃ i, {x ∈ Icc s t | ξ i x ∈ Ioo δ (1 - δ)}) ∪ T

/-- Theorem 3.32 (nri:tilted:order, eq:work-recovered).
The region in the indicator is measurable on the actual time
interval, with no off-interval regularity required. -/
theorem retained_measurable (hT : MeasurableSet T)
    (hξ : ∀ i, ContinuousOn (ξ i) (Icc s t)) (δ : ℝ) :
    MeasurableSet (retained s t ξ T δ) := by
  refine (MeasurableSet.iUnion fun i ↦ ?_).union hT
  obtain ⟨U,ho,he⟩ := continuousOn_iff_isClosed.mp (hξ i) (Ioo δ (1-δ))ᶜ isOpen_Ioo.isClosed_compl
  have hh : {x ∈ Icc s t | ξ i x ∈ Ioo δ (1 - δ)} = Icc s t \ U := by
    ext z
    have he' := Set.ext_iff.mp he z
    simp only [mem_inter_iff,mem_preimage,mem_compl_iff] at he'
    simp only [mem_ofPred_eq,Set.mem_sdiff]
    tauto
  rw [hh]
  exact measurableSet_Icc.diff ho.measurableSet

/-- Theorem 3.32 (nri:tilted:order, eq:work-recovered).
An active label is eventually strictly between both thresholds.
Exceptional graph times are retained for every δ. -/
theorem eventually_retained
    (hc : ∀ x ∈ Ioo s t, (∃ i, ξ i x ∈ Ioo 0 1) ∨ x ∈ T) :
    ∀ x ∈ Ioo s t, ∀ᶠ δ in 𝓝[>] (0 : ℝ), x ∈ retained s t ξ T δ := by
  intro x hx
  rcases hc x hx with ⟨i,h⟩|h
  · filter_upwards [Ioo_mem_nhdsGT (lt_min h.1 (sub_pos.mpr h.2))] with δ hδ
    obtain ⟨hl,hr⟩ := lt_min_iff.mp hδ.2
    exact Or.inl (mem_iUnion.mpr ⟨i,Ioo_subset_Icc_self hx,hl,by linarith⟩)
  · exact Eventually.of_forall fun _ ↦ Or.inr h

/-- Theorem 3.32 (nri:tilted:order, eq:work-integrand).
At most one unclipped label contributes to the second sum.
In the graph case use the exceptional speed estimate instead. -/
theorem boundary_terms (hd : δ ∈ Ioo (0 : ℝ) (1 / 2)) (hx : x ∈ Ioo s t)
    {R B L g : ℝ} {u : ℝ → ℝ} (hg : 0 ≤ g) (hR : 1 ≤ R) (hB : 1 ≤ B) (hL : 1 ≤ L)
    (F : Fin r → ℝ)
    (hone : ∀ i j, ξ i x ∈ Ioo 0 1 → ξ j x ∈ Ioo 0 1 → i = j)
    (hdis : ∀ i, ξ i x ∈ Ioo 0 1 → x ∉ T)
    (ha : ∀ i, ξ i x ∈ Ioo 0 1 → F i ≤ -u x / 16 + (R + 1 + L) * g)
    (ht : x ∈ T → u x ≤ (32 * (B + 1) / 7 + L) * g) :
    (∑ i, if δ < ξ i x ∧ ξ i x < 1 - δ then F i else 0) ≤
      -(1 / 16) * (retained s t ξ T δ).indicator u x + (R + 16 * (B + 1) + L + 2) * g := by
  have hr := mul_le_mul_of_nonneg_right hR hg
  have hb := mul_le_mul_of_nonneg_right hB hg
  have hl := mul_le_mul_of_nonneg_right hL hg
  have hs : Ioo δ (1-δ) ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo hd.1.le (sub_le_self _ hd.1.le)
  by_cases hT : x ∈ T
  · have hm : x ∈ retained s t ξ T δ := Or.inr hT
    rw [indicator_of_mem hm u,Finset.sum_eq_zero]
    · linarith only [ht hT,hr,hb,hl,hg]
    · intro i _
      exact ite_eq_right fun hi ↦ hdis i (hs hi) hT
  by_cases h : ∃ i, δ < ξ i x ∧ ξ i x < 1-δ
  · obtain ⟨i,hi⟩ := h
    have hmem : x ∈ retained s t ξ T δ :=
      Or.inl (mem_iUnion.mpr ⟨i,Ioo_subset_Icc_self hx,hi⟩)
    rw [indicator_of_mem hmem u,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),ite_eq_left hi]
    · linarith only [ha i (hs hi),hb,hg]
    · intro j _ hj
      exact ite_eq_right (fun hh ↦ hj (hone j i (hs hh) (hs hi)))
  rw [Finset.sum_eq_zero]
  · have hm : x ∉ retained s t ξ T δ := by
      intro h'
      obtain ⟨i,hi⟩ := mem_iUnion.mp (h'.resolve_right hT)
      exact h ⟨i,hi.2⟩
    rw [indicator_of_notMem hm u]
    linarith only [hr,hb,hl,hg]
  · intro i _
    exact ite_eq_right fun hi ↦ h ⟨i,hi⟩

#print axioms retained
#print axioms retained_measurable
#print axioms eventually_retained
#print axioms boundary_terms

end DefinableGradient.Levels.WorkOrder
