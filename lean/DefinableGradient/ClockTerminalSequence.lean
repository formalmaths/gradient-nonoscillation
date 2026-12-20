module

public import DefinableGradient.ClockTerminalScale
import Mathlib.Tactic.Linarith

/-! # Cofinality and sequential approach to the oriented endpoint -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations.Clock
open Matrix AbsolutelyContinuousOnInterval

variable (C : Clock) {z : ℝ} {d b : ℝ} {τ : ℝ → ℝ} {y : ℝ → Point C.n}
local notation "J₀" => oriented C.I z
local notation "P₀" => Set.inter (oriented C.I z) (Ioi d)
local notation "K₀" => interior (τ '' P₀)
local notation "O₀" => Set.inter K₀ (Ioi (τ b))

/-- Corollary 8.2 (nri:clocks, before eq:obs-terminal is concluded).
Choose a cofinal sequence of times beyond b along which the original
nonnegative quantity tends to zero, allowing either kind of endpoint. -/
theorem lower_sequence (hz : z ∈ C.Z) (hb : b ∈ J₀) :
    ∃ r : ℕ → ℝ, (∀ i, r i ∈ J₀ ∩ Ioi b) ∧ (∀ s ∈ J₀, ∀ᶠ i in atTop, s < r i) ∧
      Tendsto (fun i ↦ ‖turn C.θ z (r i) - C.p z‖ ^ C.v z) atTop (𝓝 0) := by
  obtain ⟨s, hs⟩ := C.hI.2
  obtain ⟨t, ht, hcof⟩ := oriented_sequence hs (C.hZ.2 z hz)
  have hj (i : ℕ) : max b (z * t i) ∈ J₀ := by
    rcases max_choice b (z * t i) with h | h
    · rw [h]; exact hb
    · rw [h]; exact mem_image_of_mem _ (ht i)
  choose r hr hsmall using fun i : ℕ ↦ C.lower z hz (1 / ((i : ℝ) + 1))
    (by positivity) _ (hj i)
  refine ⟨r, fun i ↦ ⟨(hr i).1, lt_of_le_of_lt (le_max_left _ _) (hr i).2⟩, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    filter_upwards [hcof s hs] with i hi
    exact hi.trans (lt_of_le_of_lt (le_max_right _ _) (hr i).2)
  · exact squeeze_zero (fun i ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (fun i ↦ (hsmall i).le) tendsto_one_div_add_atTop_nhds_zero_nat

/-- Corollary 8.2 (nri:clocks).
The clock sends every time past b into K. For every level below the
right end of K it eventually stays strictly above that level. -/
theorem clock_cofinal (hz : z ∈ C.Z) (hb : b ∈ P₀)
    (hτ : ContinuousOn τ P₀) (hm : MonotoneOn τ P₀)
    (hsup : ∀ t ∈ P₀, ∃ s ∈ P₀, τ t < τ s)
    (hτb : τ b ∈ K₀) :
    (∀ r ∈ J₀ ∩ Ioi b, τ r ∈ K₀) ∧
      ∀ u ∈ K₀, ∃ a ∈ J₀ ∩ Ioi b, ∀ r ∈ J₀ ∩ Ioi a, u < τ r := by
  have hp := (C.oriented_convex hz).inter (convex_Ioi d)
  have hi := (hp.isPreconnected.image τ hτ).ordConnected
  constructor
  · intro r hr
    have hrp : r ∈ P₀ := ⟨hr.1, lt_trans hb.2 hr.2⟩
    rcases (hm hb hrp (le_of_lt hr.2)).eq_or_lt with he | hlt
    · rwa [← he]
    obtain ⟨s, hs, hgt⟩ := hsup r hrp
    have hsub := hi.out (mem_image_of_mem τ hb) (mem_image_of_mem τ hs)
    exact interior_maximal (Ioo_subset_Icc_self.trans hsub) isOpen_Ioo ⟨hlt, hgt⟩
  · intro u hu
    have hmax : max u (τ b) ∈ K₀ := by
      rcases max_choice u (τ b) with h | h <;> rw [h] <;> assumption
    obtain ⟨t, ht, he⟩ := interior_subset hmax
    obtain ⟨a, ha, hta⟩ := hsup t ht
    rw [he, max_lt_iff] at hta
    have hba : b < a := lt_of_not_ge fun h ↦ hta.2.not_ge (hm ha hb h)
    refine ⟨a, ⟨ha.1, hba⟩, ?_⟩
    intro r hr
    exact hta.1.trans_le (hm ha ⟨hr.1, lt_trans ha.2 hr.2⟩ (le_of_lt hr.2))

#print axioms lower_sequence
#print axioms clock_cofinal

end DefinableGradient.Observations.Clock
