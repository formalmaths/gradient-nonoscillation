module

public import DefinableGradient.ExteriorCutsCollar

/-! # Three ordered times and the punctured time domain -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.Exterior
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits

variable (C : Data) {a b : Point C.m → ℝ} {l p c : ℝ} {D G : Set ℝ}

/-- Lemma 4.3 (lem:exterior, eq:exterior-puncture).
If positive times are not late, both the zero and nonzero events
are recurrent. A unit cut avoiding an entire late domain would
permit three ordered visits contradicting the convexity from 2.59. -/
theorem puncture (hn : C.positiveTimes ∉ C.𝓓)
    {O : Set (Point C.m)} (hO : O ∈ C.baseFamily) (ha : a ∈ C.widths)
    (hret : ∀ I ⊆ (C.𝓙 ∩ C.B ⁻¹' O) \ C.cut a 1, IsCompact I → Convex ℝ I →
      Convex ℝ {t ∈ I | C.n t = 0}) :
    C.J \ C.cut a 1 ∉ C.𝓓 ∧ C.cut a 1 ∉ C.𝓓 := by
  let Z := C.𝓙 ∩ C.n ⁻¹' {0}
  have hj := C.time.domain C.visits.1
  have hz : Z ⊆ C.J := inter_subset_left.trans hj
  have hr : Recurrent C.J C.𝓓 Z := by
    intro h
    apply hn
    refine C.time.upward (C.time.inter C.visits.1 h) ?_ (inter_subset_left.trans hj)
    rintro t ⟨ht,_,h'⟩
    refine ⟨ht,?_⟩
    change 0 < C.ρ t
    rw [(C.radii.2.2 _ ht).2]
    exact norm_pos_iff.mpr (fun he ↦ h' ⟨ht,he⟩)
  have hmax : MaximalTimeFilter (d := dim C.m C.k) C.J C.𝓓 C.x C.A :=
    ⟨C.time,C.alternation,C.maximal⟩
  constructor
  · intro h
    let E := fun i : Fin 3 ↦ if i = 1 then C.J \ Z else Z
    have he (i) : E i ⊆ C.J := by
      unfold E
      split
      · exact sdiff_subset
      · exact hz
    have hr' (i) : Recurrent C.J C.𝓓 (E i) := by
      unfold E
      split
      · unfold Recurrent
        rw [sdiff_sdiff_cancel_left hz]
        exact C.nonzero
      · exact hr
    obtain ⟨I,⟨x,_,y,_,_,rfl⟩,hi,t,ht,hm⟩ :=
      ordered_visits hmax (C.time.inter hO.2.2 h) (by decide : 0 < 3) E he hr'
    have h₀ : t 0 ∈ Z := (ht 0).2
    have h₁ : t 1 ∈ C.J \ Z := (ht 1).2
    have h₂ : t 2 ∈ Z := (ht 2).2
    have hst := hm (by decide : (0 : Fin 3) < 1)
    have htv := hm (by decide : (1 : Fin 3) < 2)
    have hs := (Icc_subset_Icc (ht 0).1.1 (ht 2).1.2).trans hi
    have hc := hret (Icc (t 0) (t 2)) (fun _ hv ↦ ⟨(hs hv).1,(hs hv).2.2⟩)
      isCompact_Icc (convex_Icc _ _)
    have hmid := hc.ordConnected.out
      (show t 0 ∈ {v ∈ Icc (t 0) (t 2) | C.n v = 0} from
        ⟨left_mem_Icc.mpr (hst.trans htv).le,h₀.2⟩)
      (show t 2 ∈ {v ∈ Icc (t 0) (t 2) | C.n v = 0} from
        ⟨right_mem_Icc.mpr (hst.trans htv).le,h₂.2⟩)
      (show t 1 ∈ Icc (t 0) (t 2) from ⟨hst.le,htv.le⟩)
    exact h₁.2 ⟨(hi (ht 1).1).1.1,hmid.2⟩
  · intro hcut
    apply hn
    refine C.time.upward hcut ?_ (inter_subset_left.trans hj)
    exact fun _ ht ↦ ⟨ht.1,(mul_pos zero_lt_one
      (ha.1 _ (C.tube.1 (C.coords _ ht.1).1).1)).trans_le ht.2⟩

/-- Lemma 4.3(i) (lem:exterior). The puncture estimate forces
access to the chosen width if positive times are not already late. -/
theorem positive_times : C.positiveTimes ∈ C.exterior := by
  by_cases h : C.positiveTimes ∈ C.𝓓
  · exact C.inclusion h
  obtain ⟨O,hO,_,a,ha,_,hret⟩ := no_return C
  obtain ⟨h₁,h₂⟩ := puncture C h hO ha hret
  have ha' : a ∈ C.accessed := by
    by_contra hn
    exact (no_cut C ha hn).elim (fun h ↦ h₂ (h 1 zero_lt_one))
      (fun h ↦ h₁ (h 1 zero_lt_one))
  refine (time_filter C).upward (cut_mem C ha' zero_lt_one) ?_
    (inter_subset_left.trans (C.time.domain C.visits.1))
  exact fun _ ht ↦ ⟨ht.1,(mul_pos zero_lt_one
    (ha.1 _ (C.tube.1 (C.coords _ ht.1).1).1)).trans_le ht.2⟩

#print axioms puncture
#print axioms positive_times

end DefinableGradient.Excursions.Exterior
