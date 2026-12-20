module

public import DefinableGradient.WorkOrderOriginal
public import DefinableGradient.ReturnLegs

/-! # Cumulative limiting work and the interval swept out by its labels -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

variable {r : ℕ} {d : Fin r → ℝ → ℝ}

/-- Lemma 6.5 (lem:return-work, after eq:return-truncate). Add the
terminal mass of every preceding band to the limiting primitive. -/
def cumulative (d : Fin r → ℝ → ℝ) (i : Fin r) (t : ℝ) : ℝ :=
  (∑ j with j < i, d j 1) + d i t

/-- Lemma 6.5 (lem:return-work, after eq:return-truncate). The possible
limiting work values, including the value below all bands. -/
def samples (d : Fin r → ℝ → ℝ) : Set ℝ :=
  {0} ∪ ⋃ i, cumulative d i '' Ioo 0 1

/-- Lemma 6.5 (lem:return-work, after eq:return-truncate). The closed
images of the successive bands meet end to end. The intermediate
value theorem on each band gives the whole interval after closure,
including when there are no bands. -/
theorem samples_closure (hc : ∀ i, ContinuousOn (d i) (Icc 0 1))
    (hm : ∀ i, MonotoneOn (d i) (Icc 0 1)) (hz : ∀ i, d i 0 = 0) :
    closure (samples d) = Icc 0 (∑ i, d i 1) := by
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hp (i) : 0 ≤ d i 1 := (hz i).symm.le.trans (hm i h₀ h₁ zero_le_one)
  have hzero : 0 ∈ samples d := Or.inl rfl
  apply Subset.antisymm
  · apply closure_minimal _ isClosed_Icc
    rintro x (hx|hx)
    · rw [mem_singleton_iff.mp hx]
      exact ⟨le_rfl,Finset.sum_nonneg fun i _ ↦ hp i⟩
    obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp hx
    have h := Ioo_subset_Icc_self ht
    refine ⟨add_nonneg (Finset.sum_nonneg fun j _ ↦ hp j)
      ((hz i).symm.le.trans (hm i h₀ h h.1)),?_⟩
    apply (add_le_add le_rfl (hm i h h₁ h.2)).trans
    rw [add_comm,← Finset.sum_insert (f := fun j ↦ d j 1)
      (by simp : i ∉ Finset.univ.filter (· < i))]
    exact Finset.sum_le_univ_sum_of_nonneg hp
  have step (s : Finset (Fin r)) (hs : ∀ i ∈ s, ∀ j < i, j ∈ s) :
      Icc 0 (∑ i ∈ s, d i 1) ⊆ closure (samples d) := by
    induction s using Finset.induction_on_max with
    | empty => simpa using (singleton_subset_iff.mpr (subset_closure hzero))
    | insert i s hi ih =>
      have hn : i ∉ s := fun h ↦ (hi i h).false
      have he : Finset.univ.filter (· < i) = s := by
        ext j
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨fun h ↦ (Finset.mem_insert.mp (hs i (Finset.mem_insert_self _ _) j h)).resolve_left
          h.ne,hi j⟩
      have ih' := ih (fun a ha j hj ↦ by
        rw [← he]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.trans (hi a ha)⟩)
      intro x hx
      rcases le_or_gt x (∑ j ∈ s, d j 1) with h|h
      · exact ih' ⟨hx.1,h⟩
      have hx' : x ∈ Icc (cumulative d i 0) (cumulative d i 1) := by
        rw [Finset.sum_insert hn,add_comm] at hx
        simpa only [cumulative,he,hz,add_zero] using
          (show x ∈ Icc (∑ j ∈ s, d j 1) ((∑ j ∈ s, d j 1) + d i 1) from ⟨h.le,hx.2⟩)
      have hcont : ContinuousOn (cumulative d i) (Icc 0 1) := continuousOn_const.add (hc i)
      obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc zero_le_one hcont hx'
      have hmap : MapsTo (cumulative d i) (Ioo 0 1) (samples d) :=
        fun _ h ↦ Or.inr (mem_iUnion.mpr ⟨i,_,h,rfl⟩)
      rw [← closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)] at hcont ht
      exact hmap.closure_of_continuousOn hcont ht
  exact step Finset.univ fun _ _ _ _ ↦ Finset.mem_univ _

#print axioms cumulative
#print axioms samples
#print axioms samples_closure

end DefinableGradient.Return.DiskWork
