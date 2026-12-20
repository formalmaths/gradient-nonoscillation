module

public import DefinableGradient.PolarItinerarySmall

/-! # The two-state partition forces an accessed width -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Height
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open FrameRows ExteriorOrder

variable (C : Excursions.Data) {t : ℝ} {y : Point C.m}

/-- Theorem 4.8 (nri:polar, it:polar-access). The two cells of
the indicator partition, deleting any empty cell. -/
def states := ({C.A,C.Aᶜ} : Set (Set (Point (dim C.m C.k)))) \ {∅}

/-- Theorem 4.8 (nri:polar, it:polar-access). The state partition
is nonempty, finite and definable. -/
theorem states_data : states C ∈ Blocks.Part univ ∧ (states C).Finite ∧
    0 < (states C).ncard ∧ ∀ A ∈ states C, C.S.DefSet A := by
  have hf : (states C).Finite := ((finite_singleton C.Aᶜ).insert C.A).sdiff
  have hp : states C ∈ Blocks.Part univ := by
    constructor
    · intro A h
      exact ⟨subset_univ _,ne_empty_iff_nonempty.mp (fun he ↦ h.2 (mem_singleton_iff.mpr he))⟩
    intro x _
    by_cases hx : x ∈ C.A
    · refine ⟨C.A,⟨⟨mem_insert _ _,fun he ↦
        (show C.A.Nonempty from ⟨x,hx⟩).ne_empty (mem_singleton_iff.mp he)⟩,hx⟩,?_⟩
      rintro A ⟨⟨ha,_⟩,hA⟩
      rcases ha with h|h
      · exact h
      rw [mem_singleton_iff.mp h] at hA
      exact (hA hx).elim
    refine ⟨C.Aᶜ,⟨⟨mem_insert_of_mem _ (mem_singleton _),fun he ↦
      (show (C.Aᶜ).Nonempty from ⟨x,hx⟩).ne_empty (mem_singleton_iff.mp he)⟩,hx⟩,?_⟩
    rintro A ⟨⟨ha,_⟩,hA⟩
    rcases ha with h|h
    · exact (hx (h ▸ hA)).elim
    exact mem_singleton_iff.mp h
  obtain ⟨A,⟨hA,_⟩,_⟩ := hp.2 0 (mem_univ _)
  refine ⟨hp,hf,(ncard_pos hf).mpr ⟨A,hA⟩,?_⟩
  rintro B ⟨hb,_⟩
  rcases hb with rfl|h
  · exact C.definable
  rw [mem_singleton_iff.mp h]
  exact C.S.complement C.definable

/-- Theorem 4.8 (nri:polar, it:polar-access). Lemma 2.14
turns a piece count into exclusion of a longer alternating chain. -/
theorem no_long_chain {I : Set ℝ} {m : ℕ+}
    (hi : I ∈ PieceBlocks (d := dim C.m C.k) C.J C.x (states C) m) :
    chains C.x C.A I (m.val + 1) = ∅ := by
  obtain ⟨_,_,P,hP,hf,hc,hconv,hmem⟩ := hi
  apply no_chain_of_partition hP hf hc
  intro Z hz
  obtain ⟨A,⟨ha,_⟩,hA⟩ := hmem _ hz
  obtain ⟨u,hu⟩ := (hP.1 _ hz).2
  refine ⟨hconv Z hz,ncard_eq_one.mpr ⟨hit C.x C.A u,Subset.antisymm ?_
    (singleton_subset_iff.mpr (mem_image_of_mem _ hu))⟩⟩
  rintro _ ⟨b,hb,rfl⟩
  have h₁ := hA (mem_image_of_mem C.x hb)
  have h₂ := hA (mem_image_of_mem C.x hu)
  rw [mem_singleton_iff,hit,hit]
  rcases ha with rfl|h
  · rw [indicator_of_mem h₁,indicator_of_mem h₂]
  rw [mem_singleton_iff.mp h] at h₁ h₂
  rw [indicator_of_notMem h₁,indicator_of_notMem h₂]

/-- Theorem 4.8(vi) (nri:polar, it:polar-access). Unbounded
alternation separates the two time filters. Use 4.3 and 3.2. -/
theorem access {E : Set (Point (C.m + 1))}
    (hi : ∀ 𝓐 ∈ Blocks.Part (univ : Set (Point (dim C.m C.k))), 𝓐.Finite → 0 < 𝓐.ncard →
      (∀ A ∈ 𝓐, C.S.DefSet A) → ∃ m : ℕ+, ∀ ε : ℝ, 0 < ε →
      ∃ B ∈ C.exterior, B ⊆ times C E ∧ ∀ s ∈ B, ∀ t ∈ B, s ≤ t → Icc s t ⊆ B →
        Icc s t ∈ PieceBlocks (d := dim C.m C.k) C.J C.x 𝓐 m ∧
          (∫ b in s..t, ‖deriv C.ω b‖) < ε) :
    C.accessed ≠ ∅ ∧ 1 ≤ C.m := by
  obtain ⟨hp,hf,hn,hd⟩ := states_data C
  obtain ⟨r,h⟩ := hi _ hp hf hn hd
  obtain ⟨V,hV,_,hw⟩ := h 1 one_pos
  have hchains (I) (hb : IsBlock C.J I) (hs : I ⊆ V) :
      chains C.x C.A I (r.val + 1) = ∅ := by
    obtain ⟨a,_,b,_,hab,rfl⟩ := hb
    exact no_long_chain C (hw a (hs (left_mem_Icc.mpr hab)) b
      (hs (right_mem_Icc.mpr hab)) hab hs).1
  have hne : C.exterior ≠ C.𝓓 := by
    intro he
    obtain ⟨I,hb,hs,hc⟩ := C.alternation V (he ▸ hV) (r.val+1) (Nat.succ_pos _)
    exact hc.ne_empty (hchains I hb hs)
  have ha : C.accessed ≠ ∅ := fun he ↦ hne ((exterior_original C).1.2.2.2 he)
  obtain ⟨a,ha'⟩ := ne_empty_iff_nonempty.mp ha
  exact ⟨ha,(WidthVisits.access C ha').1⟩

#print axioms states
#print axioms states_data
#print axioms no_long_chain
#print axioms access

end DefinableGradient.Polar.Height
