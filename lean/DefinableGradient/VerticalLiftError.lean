module

public import DefinableGradient.VerticalLiftPerturb

/-! # The normalized label error -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.Vertical
open Matrix OMinimal Formula Minimum NormalChart Time ScalarCounts

variable (C : Width) {p e : Point C.k} {H : ℝ} {E : Set (Point (C.m + 1))}
  {Y : Point C.m → ℝ → Point (C.m + 1)}

/-- Lemma 3.33 (lem:s3-lift, eq:s3-cut-coordinate), subtract the two
height equations and use the unit covector, the Lipschitz inequality
for h, and the mean value bound for a. -/
theorem coordinate_error (hY : ∀ b ∈ C.U, ∀ s, Y b s = concatenate b
      (singletonCoord (⟪e, C.h b⟫ + C.a b * (⟪e, p⟫ + s)))) (he : ‖e‖ = 1)
    {A : ℝ} (hA : 1 ≤ A) (hl : ∀ x ∈ C.U, ∀ b ∈ C.U, ‖C.h x - C.h b‖ ≤ A * ‖x - b‖)
    {q} {b} {s δ : ℝ} (hb : b ∈ C.U) (hx : base C.m q ∈ C.U) (hs : 0 < s)
    (h1 : ‖base C.m q - b‖ ≤ δ) (h2 : |height C.m q - height C.m (Y b s)| ≤ δ)
    (h3 : |C.a (base C.m q) - C.a b| ≤ δ) :
    C.a (base C.m q) * |label C p e q - s| ≤ δ * (1 + A + ‖p‖ + s) := by
  let x := base C.m q
  let d := label C p e q
  have hq : height C.m q = ⟪e,C.h x⟫ + C.a x * (⟪e,p⟫ + d) := by
    have h := (coordinates C hY hx d).2.1
    unfold d at h
    rw [recover C hY q hx] at h
    exact h
  have hh := (coordinates C hY hb s).2.1
  have hu : |⟪e,C.h x - C.h b⟫| ≤ A * δ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [he,one_mul]
    exact (hl x hx b hb).trans (mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hA))
  have hp : |⟪e,p⟫ + s| ≤ ‖p‖ + s := by
    refine (abs_add_le _ _).trans (add_le_add ?_ (abs_of_pos hs).le)
    simpa only [he,one_mul] using abs_real_inner_le_norm e p
  have hd : 0 ≤ δ := (norm_nonneg _).trans h1
  have ha : 0 < C.a x := C.width.2.1 _ hx
  have hi : C.a x * (d - s) = (height C.m q - height C.m (Y b s)) -
      ⟪e,C.h x - C.h b⟫ - (C.a x - C.a b) * (⟪e,p⟫ + s) := by
    rw [hq,hh,inner_sub_right]
    ring
  change C.a x * |d - s| ≤ _
  rw [← abs_of_pos ha,← abs_mul,hi]
  refine (abs_sub _ _).trans ?_
  have h4 : |(C.a x - C.a b) * (⟪e,p⟫ + s)| ≤ δ * (‖p‖ + s) := by
    rw [abs_mul]
    exact mul_le_mul h3 hp (abs_nonneg _) hd
  exact (add_le_add ((abs_sub _ _).trans (add_le_add h2 hu)) h4).trans_eq (by ring)

#print axioms coordinate_error

end DefinableGradient.Visits.Vertical
