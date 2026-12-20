module

public import DefinableGradient.ClockIntegral

/-! # Descending the path to the real clock image -/

@[expose] public section
noncomputable section
namespace DefinableGradient

open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace Observations.Clock
open Blocks

variable {n : ℕ} {x : ℝ → Point n} {V : Point n → Point n} {P : Set ℝ} {τ : ℝ → ℝ}

/-- Corollary 8.2 (nri:clocks, eq:obs-fibres and eq:obs-lift).
On every closed interval use its attained maximum. The estimate
descends to the real image of the integrated clock even on flat fibres. -/
theorem lift (hp : Convex ℝ P) (hv : ContinuousOn (V ∘ x) P)
    (hc : ContinuousOn τ P) (hm : MonotoneOn τ P)
    (hf : ∀ s ∈ P, ∀ t ∈ P, s ≤ t → ∀ M : ℝ, (∀ r ∈ Icc s t, ‖V (x r)‖ ≤ M) →
      ‖x t - x s‖ ≤ M * (τ t - τ s)) :
    ∃ y : ℝ → Point n, (∀ r ∈ P, y (τ r) = x r) ∧
      (∀ s ∈ P, ∀ t ∈ P, s ≤ t → ∃ r ∈ Icc s t,
        IsMaxOn (fun u ↦ ‖V (x u)‖) (Icc s t) r ∧
        LipschitzOnWith ⟨‖V (x r)‖, norm_nonneg _⟩ y (Icc (τ s) (τ t))) ∧
      LocallyLipschitzOn (interior (τ '' P)) y := by
  classical
  have hsub := (convex_iff_ordConnected.mp hp).out
  have bound (s) (hs : s ∈ P) (t) (ht : t ∈ P) (hst : s ≤ t) :
      ∃ r ∈ Icc s t, IsMaxOn (fun u ↦ ‖V (x u)‖) (Icc s t) r ∧
        ∀ a ∈ Icc s t, ∀ b ∈ Icc s t,
          dist (x a) (x b) ≤ ‖V (x r)‖ * dist (τ a) (τ b) := by
    obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst)
      (hv.norm.mono (hsub hs ht))
    refine ⟨r, hr, hmax, ?_⟩
    intro a ha b hb
    wlog hab : b ≤ a generalizing a b
    · rw [dist_comm, dist_comm (τ a)]
      exact this b hb a ha (le_of_not_ge hab)
    have ha' := hsub hs ht ha
    have hb' := hsub hs ht hb
    rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hm hb' ha' hab))]
    exact hf b hb' a ha' hab _ (fun u hu ↦ hmax ⟨hb.1.trans hu.1, hu.2.trans ha.2⟩)
  have he (a) (ha : a ∈ P) (b) (hb : b ∈ P) (heq : τ a = τ b) : x a = x b := by
    wlog hab : a ≤ b generalizing a b
    · exact (this b hb a ha heq.symm (le_of_not_ge hab)).symm
    obtain ⟨r, _, _, h⟩ := bound a ha b hb hab
    have e := h a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab)
    rw [heq, dist_self, mul_zero] at e
    exact dist_le_zero.mp e
  have hsel (u) (hu : u ∈ τ '' P) : ∃ a ∈ P, τ a = u := hu
  choose! g hg hg' using hsel
  let y := x ∘ g
  have hy (r) (hr : r ∈ P) : y (τ r) = x r :=
    he _ (hg _ (mem_image_of_mem _ hr)) _ hr (hg' _ (mem_image_of_mem _ hr))
  have hl (s) (hs : s ∈ P) (t) (ht : t ∈ P) (hst : s ≤ t) :
      ∃ r ∈ Icc s t, IsMaxOn (fun u ↦ ‖V (x u)‖) (Icc s t) r ∧
        LipschitzOnWith ⟨‖V (x r)‖, norm_nonneg _⟩ y (Icc (τ s) (τ t)) := by
    obtain ⟨r, hr, hmax, hb⟩ := bound s hs t ht hst
    refine ⟨r, hr, hmax, LipschitzOnWith.of_dist_le_mul ?_⟩
    rw [← (hc.mono (hsub hs ht)).image_Icc_of_monotoneOn hst (hm.mono (hsub hs ht))]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb', rfl⟩
    rw [hy _ (hsub hs ht ha), hy _ (hsub hs ht hb')]
    exact hb a ha b hb'
  refine ⟨y, hy, hl, ?_⟩
  intro r hr
  obtain ⟨u, v, ⟨hu, hv'⟩, hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (mem_interior_iff_mem_nhds.mp hr)
  obtain ⟨u', h₁, h₂⟩ := exists_between hu
  obtain ⟨v', h₃, h₄⟩ := exists_between hv'
  obtain ⟨s, hs, rfl⟩ := hi (show u' ∈ _ from ⟨h₁, h₂.trans hv'⟩)
  obtain ⟨t, ht, rfl⟩ := hi (show v' ∈ _ from ⟨hu.trans h₃, h₄⟩)
  obtain ⟨a, _, _, hlip⟩ := hl s hs t ht (hm.reflect_lt hs ht (h₂.trans h₃)).le
  exact ⟨_, _, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds h₂ h₃), hlip⟩

#print axioms lift

end Observations.Clock

end DefinableGradient
