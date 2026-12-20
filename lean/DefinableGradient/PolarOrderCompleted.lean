module

public import DefinableGradient.PolarOrderLimit

/-! # The ordered work and its exterior limit -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.ExteriorOrder
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {O : Set (Point (C.m + 1))} {s t : ℝ}

/-- Theorem 4.8(i)–(iv) (nri:polar, it:polar-amplify, it:polar-order,
it:polar-work, it:polar-cost). The data retained for
the itinerary argument, with the exterior limit α. -/
theorem ordered_work :
    ∃ E ∈ family C, IsOpen E ∧
    ∃ (n q : ℕ+) (R α : ℝ) (j : Point (C.m + 1) → Point n)
      (l : Point (C.m + 1) → Point q) (w : Point (C.m + 1) × ℝ → ℝ) (W : ℝ → ℝ),
    1 ≤ R ∧ Bornology.IsBounded (j '' E) ∧ C.S.DefMap E j ∧ ContDiffOn ℝ 2 j E ∧
    Bornology.IsBounded (l '' E) ∧ C.S.DefMap E l ∧ ContDiffOn ℝ 2 l E ∧
    Bornology.IsBounded (w '' (E ×ˢ univ)) ∧ ContinuousOn w (E ×ˢ univ) ∧
    Bornology.IsBounded (W '' times C E) ∧
    (∀ τ : ℝ, 0 < τ → ∃ O ∈ family C, O ⊆ E ∧ ∀ y ∈ O, ∀ c,
      ‖fderiv ℝ L.ψ y c‖ ≤ τ * ‖fderiv ℝ j y c‖) ∧
    (∀ b ∈ times C E, W b = w (C.Q b, C.energy b)) ∧
    (∀ s ∈ times C E, ∀ t ∈ times C E, s ≤ t → Icc s t ⊆ times C E →
      W t - W s ≤ -(16 : ℝ)⁻¹ * (∫ b in s..t, ‖deriv C.ω b‖) +
        R * (∫ b in s..t, ‖deriv (l ∘ C.Q) b‖)) ∧
    (∀ y ∈ E, ∀ u v : ℝ, u ≤ v → w (y,u) ≤ w (y,v)) ∧
    HasLimit C.exterior (times C E) W α := by
  obtain ⟨E,hE,ho,n,q,R,j,l,w,W,hR,hjb,hjd,hj,hlb,hld,hl,hwb,hw,hWb,hamp,
    hW,hcost,hbar,r,e,π,μ,d,hsum,h⟩ := work C L
  have hp i := (h i).2.2.1
  have hμ i := (h i).2.2.2.1
  have hd i := (h i).2.2.2.2.1
  have he i := (h i).2.2.2.2.2.1
  have hi i := (h i).2.2.2.2.2.2.1
  have hπ i := (h i).2.2.2.2.2.2.2.1
  have hm i := (h i).2.2.2.2.2.2.2.2.1
  have hd' i := (h i).2.2.2.2.2.2.2.2.2.1
  have hu i := (h i).2.2.2.2.2.2.2.2.2.2
  have hcut := cut C hsum hp hi hπ hm hE ho hμ hd hu he hbar
  obtain ⟨α,hα⟩ := sum_limit C hE hp hcut hd hd'
  exact ⟨E,hE,ho,n,q,R,α,j,l,w,W,hR,hjb,hjd,hj,hlb,hld,hl,hwb,hw,hWb,hamp,hW,hcost,
    fun y hy a b hab ↦ (increments C hsum hp hπ hm y hy a b hab).1,
    work_limit C hE hsum hW hp hμ hd hu hα⟩

#print axioms ordered_work

end DefinableGradient.Polar.ExteriorOrder
