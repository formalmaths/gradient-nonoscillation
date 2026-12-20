module

public import DefinableGradient.ClockCritical
public import DefinableGradient.ClockTerminalScale

/-! # Attained energy and the last critical value -/

@[expose] public section
noncomputable section
namespace DefinableGradient

open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace Observations.Clock
open Blocks

variable {O : Set ℝ}

/-- Corollary 8.2 (nri:clocks, eq:obs-terminal).
Move the cutoff strictly to the right while staying in the open interval. -/
theorem later (ho : IsOpen O) {a : ℝ} (ha : a ∈ O) : ∃ b ∈ O, a < b := by
  obtain ⟨b, hb, h⟩ : (O ∩ Ioi a).Nonempty :=
    Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ha))
      (self_mem_nhdsWithin (s := Ioi a)))
  exact ⟨b, hb, h⟩

/-- Corollary 8.2 (nri:clocks, before eq:obs-integrability).
If the infimum is not attained, the energy drops strictly after
each point, so a single cutoff eliminates all critical values. -/
theorem avoid_levels {h : ℝ → ℝ} (ha : AntitoneOn h O)
    (hl : ¬ ∃ s ∈ O, ∀ t ∈ O, h s ≤ h t)
    (A : Set ℝ) (hf : A.Finite) {T : ℝ} (hT : T ∈ O) (ho : IsOpen O) :
    (∀ s ∈ O, ∃ t ∈ O, s < t ∧ h t < h s) ∧
    ∃ c ∈ O ∩ Ioi T, ∀ r ∈ O ∩ Ioi c, h r ∉ A := by
  have hdrop (s) (hs : s ∈ O) : ∃ t ∈ O, s < t ∧ h t < h s := by
    have hh : ¬ ∀ t ∈ O, h s ≤ h t := fun hh ↦ hl ⟨s, hs, hh⟩
    push Not at hh
    obtain ⟨t, ht, hlt⟩ := hh
    exact ⟨t, ht, lt_of_not_ge (fun hle ↦ hlt.not_ge (ha ht hs hle)), hlt⟩
  refine ⟨hdrop, ?_⟩
  induction A, hf using Set.Finite.induction_on with
  | empty =>
    obtain ⟨c, hc, hlt⟩ := later ho hT
    exact ⟨c, ⟨hc, hlt⟩, fun _ _ ↦ notMem_empty _⟩
  | @insert a A _ _ ih =>
    obtain ⟨c, hc, hcut⟩ := ih
    by_cases hm : a ∈ h '' O
    · obtain ⟨s, hs, rfl⟩ := hm
      obtain ⟨t, ht, _, hlt⟩ := hdrop s hs
      have hm : max t c ∈ O := by
        rcases max_choice t c with h|h <;> rw [h]
        · exact ht
        · exact hc.1
      refine ⟨max t c, ⟨hm, lt_of_lt_of_le hc.2 (le_max_right _ _)⟩, ?_⟩
      rintro r ⟨hr, hr'⟩
      obtain ⟨ht', hc'⟩ := max_lt_iff.mp hr'
      exact fun h ↦ (mem_insert_iff.mp h).elim
        (ha ht hr ht'.le |>.trans_lt hlt).ne (hcut r ⟨hr, hc'⟩)
    · refine ⟨c, hc, fun r hr h ↦ ?_⟩
      exact (mem_insert_iff.mp h).elim (fun he ↦ hm ⟨r, hr.1, he⟩) (hcut _ hr)

/-- Corollary 8.2 (nri:clocks, first case of eq:obs-terminal).
If the infimum is attained then the trajectory is constant on a
tail. The lower limit gives convergence for this same tail. -/
theorem attained {n : ℕ} {x : ℝ → Point n} {h : ℝ → ℝ} (ho : IsOpen O)
    (hanti : AntitoneOn h O) (hm : ∃ s ∈ O, ∀ t ∈ O, h s ≤ h t)
    (hx : ∀ s ∈ O, ∀ t ∈ O, s < t → h s = h t → ∀ r ∈ Icc s t, x r = x s)
    {T : ℝ} (hT : T ∈ O) (f : Point n → ℝ) (hl : EndLowerZero O (f ∘ x))
    (A : Set (Point n)) :
    EndZero O (f ∘ x) ∧ ∃ a ∈ O, ∃ e : ℕ, (e = 0 ∨ e = 1) ∧
      ∀ t ∈ O ∩ Ioi a, hit x A t = e := by
  classical
  obtain ⟨s, hs, hmin⟩ := hm
  have hmax : max s T ∈ O := by rcases max_choice s T with h|h <;> rw [h] <;> assumption
  obtain ⟨a, ha, hlt⟩ := later ho hmax
  have hconst (t) (ht : t ∈ O ∩ Ioi a) : x t = x s := by
    have hst := (le_max_left _ _).trans_lt (hlt.trans ht.2)
    exact hx s hs t ht.1 hst (le_antisymm (hmin _ ht.1) (hanti hs ht.1 hst.le))
      t (right_mem_Icc.mpr hst.le)
  constructor
  · intro δ hδ
    obtain ⟨r, hr, h⟩ := hl δ hδ a ha
    refine ⟨a, ha, fun t ht ↦ ?_⟩
    simpa only [Function.comp_apply, hconst t ht, hconst r hr] using h
  · refine ⟨a, ha, hit x A s, ?_, fun t ht ↦ ?_⟩
    · by_cases h : x s ∈ A <;> simp [hit, h]
    · rw [hit, hit, hconst t ht]

#print axioms later
#print axioms avoid_levels
#print axioms attained

end Observations.Clock

end DefinableGradient
