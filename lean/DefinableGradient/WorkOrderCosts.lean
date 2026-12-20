module

public import DefinableGradient.WorkOrderExceptional

/-! # The active and exceptional cost estimates -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {z : Point C.m × Point C.k} {E R g B F : ℝ}
    {w : Point C.k}

/-- Theorem 3.32 (nri:tilted:order, eq:work-active-cost).
Cauchy–Schwarz for the position term and the lower bound for Q.
Cancel aμ before using the bound on the vertical velocity. -/
theorem active_cost (ha : 0 < C.a z.1) (hR : 1 ≤ R)
    (hμ : 0 < C.μ (z.1, E)) (hA : ‖C.Astar (z.1, E)‖ ≤ C.μ (z.1, E))
    (hw : ‖w‖ ≤ g) (hp : C.p z ≤ g) (hj : ‖fderiv ℝ C.j z.1 (C.Y z)‖ ≤ g)
    (he : C.a z.1 * C.μ (z.1, E) * F = -C.Q z - C.a z.1 * ⟪C.Astar (z.1, E), w⟫)
    (hq : C.Q z ≥ C.μ (z.1, E) *
      (C.sq z / 8 - R * C.a z.1 * ‖fderiv ℝ C.j z.1 (C.Y z)‖))
    (hz : C.a z.1 * ‖C.Z z‖ ≤ 2 * C.sq z + C.L * C.a z.1 * C.p z) :
    F ≤ -C.sq z / (8 * C.a z.1) + (R + 1) * g ∧
    -C.sq z / (8 * C.a z.1) + (R + 1) * g ≤ -‖C.Z z‖ / 16 + (R + 1 + C.L) * g := by
  have hL := zero_le_one.trans C.constant
  have hg := (norm_nonneg _).trans hw
  have hu : -⟪C.Astar (z.1,E),w⟫ ≤ C.μ (z.1,E) * g :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hA hw (norm_nonneg _) hμ.le))
  constructor
  · apply le_of_mul_le_mul_left _ (mul_pos ha hμ)
    rw [he]
    have hr := zero_le_one.trans hR
    have h₁ := mul_le_mul_of_nonneg_left hj (mul_nonneg hμ.le (mul_nonneg hr ha.le))
    have h₂ := mul_le_mul_of_nonneg_left hu ha.le
    rw [show C.a z.1 * C.μ (z.1,E) * (-C.sq z / (8 * C.a z.1) + (R + 1) * g) =
      C.μ (z.1,E) * (-C.sq z / 8 + C.a z.1 * (R + 1) * g) by field_simp]
    linarith only [h₁,h₂,hq]
  · have h₁ := mul_le_mul_of_nonneg_left hp (mul_nonneg hL ha.le)
    have h₂ := mul_nonneg (mul_nonneg hL ha.le) hg
    apply le_of_mul_le_mul_left _ ha
    rw [mul_add,show C.a z.1 * (-C.sq z / (8 * C.a z.1)) = -C.sq z / 8 by field_simp]
    linarith only [hz,h₁,h₂]

/-- Theorem 3.32 (nri:tilted:order, eq:work-graph-bound).
At a stationary graph level bound Q by the position error and
separate the zero state square before cancellation. -/
theorem graph_bound (ha : 0 < C.a z.1) (hB : 1 ≤ B)
    (hs : 0 ≤ C.sq z) (hA : ‖C.Astar (z.1, E)‖ ≤ C.sq z)
    (hw : ‖w‖ ≤ g) (hp : C.p z ≤ g)
    (he : C.Q z = -C.a z.1 * ⟪C.Astar (z.1, E), w⟫)
    (hq : C.Q z ≥ 7 * C.sq z ^ 2 / 16 - B * C.a z.1 * C.p z * C.sq z)
    (hz : C.a z.1 * ‖C.Z z‖ ≤ 2 * C.sq z + C.L * C.a z.1 * C.p z) :
    7 * C.sq z ^ 2 / 16 ≤ (B + 1) * C.a z.1 * g * C.sq z ∧
    ‖C.Z z‖ ≤ (32 * (B + 1) / 7 + C.L) * g := by
  have hL := zero_le_one.trans C.constant
  have hg := (norm_nonneg _).trans hw
  have hb := zero_le_one.trans hB
  have hu : -⟪C.Astar (z.1,E),w⟫ ≤ C.sq z * g :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hA hw (norm_nonneg _) hs))
  have h : 7 * C.sq z ^ 2 / 16 ≤ (B + 1) * C.a z.1 * g * C.sq z := by
    have h₁ := mul_le_mul_of_nonneg_left hp (mul_nonneg (mul_nonneg hb ha.le) hs)
    have h₂ := mul_le_mul_of_nonneg_left hu ha.le
    linarith only [he,hq,h₁,h₂]
  have h' : 7 * C.sq z ≤ 16 * (B + 1) * C.a z.1 * g := by
    rcases hs.eq_or_lt with hs|hs
    · rw [← hs,mul_zero]
      positivity
    · apply le_of_mul_le_mul_right _ hs
      linarith only [h]
  refine ⟨h,le_of_mul_le_mul_left ?_ ha⟩
  linarith only [hz,h',mul_le_mul_of_nonneg_left hp (mul_nonneg hL ha.le)]

#print axioms active_cost
#print axioms graph_bound

end DefinableGradient.Levels.WorkOrder
