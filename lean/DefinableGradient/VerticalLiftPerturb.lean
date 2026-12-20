module

public import DefinableGradient.VerticalLiftInverse

/-! # Estimates for the perturbed vertical coordinate -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.Vertical
open Matrix OMinimal Formula Minimum NormalChart Time ScalarCounts

variable (C : Width) {p e : Point C.k} {H : ℝ} {E : Set (Point (C.m + 1))}
  {Y : Point C.m → ℝ → Point (C.m + 1)}

/-- Lemma 3.33 (lem:s3-lift, eq:s3-cut-coordinate), contract to the
two coordinate factors, use the enlarged ball, then apply the mean
value theorem to a along the segment from b to b̃. -/
theorem perturb (hY : ∀ b ∈ C.U, ∀ s, Y b s = concatenate b
      (singletonCoord (⟪e, C.h b⟫ + C.a b * (⟪e, p⟫ + s))))
    {y b : Point C.m} {s κ θ : ℝ} (hy : y ∈ C.U) (hb : b ∈ C.U)
    (hκ : κ ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    {O : Set (Point C.m)} {β : Point C.m → ℝ}
    (hball : ∀ u ∈ Metric.closedBall y ((H + 1) * C.a y),
      u ∈ O ∧ 2 * θ < β u ∧ C.a y ≤ 2 * C.a u ∧ ‖fderiv ℝ C.a u‖ ≤ 1)
    (hO : O ⊆ C.U)
    (hby : ‖b - y‖ ≤ H * C.a y) {q} (hq : ‖q - Y b s‖ ≤ κ * C.a y * s) :
    let x := base C.m q
    let L := Metric.closedBall y ((H + 1) * C.a y)
    b ∈ L ∧ x ∈ L ∧ ‖x - b‖ ≤ κ * C.a y * s ∧
      |height C.m q - height C.m (Y b s)| ≤ κ * C.a y * s ∧
      |C.a x - C.a b| ≤ κ * C.a y * s := by
  intro x L
  have ha := C.width.2.1 _ hy
  have hc : ‖x - b‖ ≤ κ * C.a y * s := by
    have hu := Fourth.norm_first (base C.m (q - Y b s))
      (singletonCoord (height C.m (q - Y b s)))
    rw [reconstruct,map_sub,(coordinates C hY hb s).1] at hu
    exact hu.trans hq
  have hr : |height C.m q - height C.m (Y b s)| ≤ κ * C.a y * s := by
    rw [← map_sub]
    exact (PiLp.norm_apply_le (q - Y b s) ((0 : Fin 1).natAdd C.m)).trans hq
  have hlt : κ * C.a y * s < C.a y := by
    have h1 := mul_lt_of_lt_one_right (mul_pos hκ.1 ha) hs.2
    exact h1.trans (mul_lt_of_lt_one_left ha hκ.2)
  have hb' : b ∈ L := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    linarith
  have hx : x ∈ L := by
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    have hh := dist_triangle x b y
    simp only [dist_eq_norm] at hh
    linarith
  have hd (u) (hu : u ∈ L) : DifferentiableAt ℝ C.a u :=
    (C.width.1.contDiffAt (C.base.1.mem_nhds (hO (hball _ hu).1))).differentiableAt
      (by norm_num)
  have h := (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le hd
    (fun u hu ↦ (hball u hu).2.2.2) hb' hx
  rw [Real.norm_eq_abs,one_mul] at h
  exact ⟨hb',hx,hc,hr,h.trans hc⟩

/-- Lemma 3.33 (lem:s3-lift, eq:s3-cut-coordinate), the exact
constant κ converts the relative error to a quarter of the label. -/
theorem quarter {A r d x s a : ℝ} (hA : 1 ≤ A) (hr : 0 ≤ r) (hs : s ∈ Ioo (0 : ℝ) 1)
    (ha : 0 < a) (hx : a ≤ 2 * x)
    (hd : x * |d - s| ≤ (8 * (2 + A + r))⁻¹ * a * s * (1 + A + r + s)) :
    x * |d - s| ≤ 1/4 * x * s ∧ s/2 < d ∧ d < 2 * s := by
  have hx' : 0 < x := by linarith
  have hp : 0 < 2 + A + r := by linarith
  have h1 : x * |d - s| ≤ 1/4 * x * s := by
    calc
      _ ≤ _ := hd
      _ ≤ (8 * (2 + A + r))⁻¹ * a * s * (2 + A + r) :=
        mul_le_mul_of_nonneg_left (by linarith [hs.2])
          (mul_nonneg (mul_nonneg (by positivity) ha.le) hs.1.le)
      _ = a * s / 8 := by field_simp
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hx hs.1.le]
  have h2 : |d - s| ≤ s/4 := le_of_mul_le_mul_left (by linarith : x * |d - s| ≤ x * (s/4)) hx'
  exact ⟨h1,by linarith [abs_le.mp h2,hs.1],by linarith [abs_le.mp h2,hs.1]⟩

#print axioms perturb
#print axioms quarter

end DefinableGradient.Visits.Vertical
