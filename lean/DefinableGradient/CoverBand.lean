module

public import DefinableGradient.CoverBandSections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform estimates for open cylinders between locally controlled functions -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Cover

variable {m : ℕ} {E : Set (Point m)}

/-- Lemma 2.37 (pre:cover), alternative decomposition argument.
Use a horizontal section followed by a vertical segment. -/
theorem whitney_full (hw : Whitney E) :
    Whitney {z : Point (m + 1) | ∃ x ∈ E, ∃ t : ℝ, z = concatenate x (singletonCoord t)} := by
  have h := whitney_sections (D := fun _ ↦ (univ : Set ℝ)) hw
    (fun _ _ ↦ convex_univ) (le_refl 0)
    (fun _ _ t _ ↦ ⟨fun _ ↦ t, rfl, fun _ _ ↦ trivial, by simp⟩)
  simpa only [mem_univ, true_and] using h

/-- Lemma 2.37 (pre:cover), alternative decomposition argument.
A fixed positive displacement from the lower boundary defines a section. -/
theorem whitney_above (hw : Whitney E) {f : Point m → ℝ} {K : ℝ}
    (hk : 0 ≤ K) (hf : LocalBound E f K) :
    Whitney {z : Point (m + 1) | ∃ x ∈ E, ∃ t ∈ Ioi (f x),
      z = concatenate x (singletonCoord t)} := by
  obtain ⟨C, hC, h⟩ := hw K hk
  refine whitney_sections (D := fun x ↦ Ioi (f x)) hw (fun _ _ ↦ convex_Ioi _) hC ?_
  intro x _ t ht
  refine ⟨fun y ↦ f y + (t - f x), by ring, fun y _ ↦ ?_, ?_⟩
  · exact lt_add_of_pos_right _ (sub_pos.mpr ht)
  · intro y hy z hz
    rw [add_sub_add_right_eq_sub]
    exact h f hf y hy z hz

/-- Lemma 2.37 (pre:cover), alternative decomposition argument.
A fixed negative displacement from the upper boundary defines a section. -/
theorem whitney_below (hw : Whitney E) {f : Point m → ℝ} {K : ℝ}
    (hk : 0 ≤ K) (hf : LocalBound E f K) :
    Whitney {z : Point (m + 1) | ∃ x ∈ E, ∃ t ∈ Iio (f x),
      z = concatenate x (singletonCoord t)} := by
  obtain ⟨C, hC, h⟩ := hw K hk
  refine whitney_sections (D := fun x ↦ Iio (f x)) hw (fun _ _ ↦ convex_Iio _) hC ?_
  intro x _ t ht
  refine ⟨fun y ↦ f y + (t - f x), by ring, fun y _ ↦ ?_, ?_⟩
  · exact add_lt_of_neg_right _ (sub_neg.mpr ht)
  · intro y hy z hz
    rw [add_sub_add_right_eq_sub]
    exact h f hf y hy z hz

/-- Lemma 2.37 (pre:cover), alternative decomposition argument.
The interpolated sections are Lipschitz with a bound independent of the
fraction used, even if the gap between the boundaries tends to zero. -/
theorem whitney_band (hw : Whitney E) {f g : Point m → ℝ} {K L : ℝ}
    (hk : 0 ≤ K) (hl : 0 ≤ L) (hf : LocalBound E f K) (hg : LocalBound E g L)
    (hfg : ∀ x ∈ E, f x < g x) :
    Whitney {z : Point (m + 1) | ∃ x ∈ E, ∃ t ∈ Ioo (f x) (g x),
      z = concatenate x (singletonCoord t)} := by
  obtain ⟨A, hA, h₁⟩ := hw K hk
  obtain ⟨B, hB, h₂⟩ := hw L hl
  refine whitney_sections (D := fun x ↦ Ioo (f x) (g x)) hw
    (fun _ _ ↦ convex_Ioo _ _) (add_nonneg hA hB) ?_
  intro x hx t ht
  let θ := (t - f x) / (g x - f x)
  have hp := sub_pos.mpr (hfg x hx)
  have hθ : 0 < θ := div_pos (sub_pos.mpr ht.1) hp
  have hθ' : θ < 1 := (div_lt_one hp).mpr (sub_lt_sub_right ht.2 _)
  have hθ₀ := sub_pos.mpr hθ'
  let σ := fun y ↦ (1 - θ) * f y + θ * g y
  refine ⟨σ, ?_, ?_, ?_⟩
  · have he : θ * (g x - f x) = t - f x := div_mul_cancel₀ _ hp.ne'
    unfold σ
    linarith
  · intro y hy
    have hy' := sub_pos.mpr (hfg y hy)
    unfold σ
    exact ⟨by linarith [mul_pos hθ hy'], by linarith [mul_pos hθ₀ hy']⟩
  · intro y hy z hz
    have he : σ y - σ z = (1 - θ) * (f y - f z) + θ * (g y - g z) := by
      unfold σ
      ring
    rw [he, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hθ₀]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hθ.le)).trans (h₁ f hf y hy z hz)
    · rw [abs_mul, abs_of_pos hθ]
      exact (mul_le_of_le_one_left (abs_nonneg _) hθ'.le).trans (h₂ g hg y hy z hz)

#print axioms whitney_full
#print axioms whitney_above
#print axioms whitney_below
#print axioms whitney_band
end DefinableGradient.Cover
