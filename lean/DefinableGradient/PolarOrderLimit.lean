module

public import DefinableGradient.PolarOrderSum

/-! # The limit of completed work along the exterior filter -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.ExteriorOrder
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {O : Set (Point (C.m + 1))} {s t : ℝ}

open Levels
variable {E : Set (Point (C.m + 1))} {θ : Point (C.m + 1) × ℝ → ℝ} {u : ℝ}

variable {r : ℕ} {π μ : Fin r → Point (C.m + 1) × ℝ → ℝ}
    {w : Point (C.m + 1) × ℝ → ℝ} {d : Fin r → ℝ → ℝ}

/-- Theorem 4.8 (nri:polar, it:polar-work). Compare W with Λ ∘ ζ
using the uniform estimates on all bands simultaneously. The denominator
r+1 also covers the empty sum. -/
theorem work_limit (hE : E ∈ family C)
    (hw : ∀ y ∈ E, ∀ a, w (y, a) = ∑ i, μ i (y, π i (y, a)))
    {W : ℝ → ℝ} (hW : ∀ b ∈ times C E, W b = w (C.Q b, C.energy b))
    (hp : ∀ i, MapsTo (π i) (E ×ˢ univ) (Icc 0 1))
    (hμ : ∀ i, ContinuousOn (μ i) (E ×ˢ Icc 0 1))
    (hd : ∀ i, ContinuousOn (d i) (Icc 0 1))
    (hu : ∀ i, Uniform (m := ⟨C.m + 1, Nat.succ_pos _⟩)
      (family C) E (fun y u ↦ μ i (y, u)) (d i))
    {α : ℝ} (hl : HasLimit C.exterior (times C E) (total d ∘ labels C π) α) :
    HasLimit C.exterior (times C E) W α := by
  intro ε hε
  have hf := (exterior_original C).1.1
  let δ := ε / (r + 1 : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have heq : (r + 1 : ℝ) * δ = ε := mul_div_cancel₀ _ (by positivity)
  choose V hv _ hv' using fun i ↦ uniform C hE hμ hd hu i hδ
  obtain ⟨H, hH, hsub, hi⟩ := hf.restrictFinite (hl _ hδ) (fun i ↦ times C (V i))
    (fun i ↦ (hv i).1.2.2) Finset.univ
  refine hf.upward hH ?_ ((sep_subset _ _).trans (hf.domain hE.1.2.2))
  intro b hb
  obtain ⟨ht, ht'⟩ := hsub hb
  refine ⟨ht, (norm_sub_le_norm_sub_add_norm_sub _ (total d (labels C π b)) _).trans_lt ?_⟩
  have ha : ‖W b - total d (labels C π b)‖ ≤ r * δ := by
    rw [hW b ht, hw _ ht.2, total, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin r, δ := by
        apply Finset.sum_le_sum
        intro i h
        rw [Real.norm_eq_abs, label]
        exact hv' i _ (hi i h hb).2 _ (hp i ⟨ht.2, mem_univ _⟩)
      _ = r * δ := by simp
  exact (add_lt_add_of_le_of_lt ha ht').trans_eq (by rw [← heq]; ring)

#print axioms work_limit

end DefinableGradient.Polar.ExteriorOrder
