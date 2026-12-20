module

public import DefinableGradient.LiftGrowthSum

/-! # Strict signed growth and the mean value theorem -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}
    {U S : Set (Point C.m)}
    {E : Point C.m → Mat (C.m + 1)} {l : Fin C.m} {i' j : Fin (C.m + 1)}
    {i₀ : Fin (C.m + 1)} {s : Bool} {t : ℝ}

/-- Lemma 4.11 (nri:pk:lift, eq:lift-growth). Insert the reciprocal
width ratio into the derivative formula for the maximizing signed
entry. The stated lower bound is strictly larger than 2μ. -/
theorem growth {hij : i₀ ≤ j}
    (hc : c ∈ large C U E (l, ⟨(i₀, j), hij⟩, s)) (hb : b ∈ C.U) (hu : c ∈ C.U)
    (hr : (C.a b)⁻¹ * C.a c ∈ Icc (1 / 2 : ℝ) 2)
    (hn : ‖transition C E b c‖ ≤ mu C)
    (ht : (mu C)⁻¹ ≤ transition C E b c j j) :
    let d := C.a b / C.a c * ∑ k ∈ Finset.Icc i₀ j,
      delta C E l c i₀ k * transition C E b c k j
    let L := (1/2) * scale C * ((mu C)⁻¹ - (C.m + 1 : ℝ) * mu C / scale C)
    2 * mu C < L ∧ L ≤ polarity s * d := by
  intro d L
  obtain ⟨hm,hR,hL⟩ := constants C
  have hp := zero_lt_one.trans_le hR
  have ha := C.width.2.1 _ hb
  have ha' := C.width.2.1 _ hu
  have h₁ : 1 / 2 ≤ C.a b / C.a c := by
    rw [le_div_iff₀ ha']
    linarith [(inv_mul_le_iff₀ ha).mp hr.2]
  let r := (mu C)⁻¹ - (C.m + 1 : ℝ) * mu C / scale C
  have h₂ : 0 < r := pos_of_mul_pos_right ((by positivity : 0 < 2 * mu C).trans hL)
    (by positivity : 0 ≤ 1/2 * scale C)
  have h₃ := (leading C hc).1
  have h₄ := sum_bound C hc _ hn ht
  refine ⟨hL,?_⟩
  unfold d L
  rw [mul_left_comm (polarity _),mul_assoc (1 / 2)]
  exact mul_le_mul h₁ ((mul_le_mul_of_nonneg_right h₃.le h₂.le).trans h₄)
    (mul_nonneg hp.le h₂.le) (div_nonneg ha.le ha'.le)

/-- Lemma 4.11 (nri:pk:lift, after eq:lift-growth). The scalar mean
value theorem forbids the asserted growth on the whole unit interval
when both endpoint values have absolute value at most μ. -/
theorem no_growth {f : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f t)
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, 2 * mu C < polarity s * deriv f t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ mu C) : False := by
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) zero_lt_one
    (fun t h ↦ (hf t h).continuousAt.continuousWithinAt)
    (fun t h ↦ (hf t (Ioo_subset_Icc_self h)).hasDerivAt)
  have h := hh r (Ioo_subset_Icc_self hr)
  rw [he,sub_zero,div_one] at h
  have h₀ := abs_le.mp (hb 0 (left_mem_Icc.mpr zero_le_one))
  have h₁ := abs_le.mp (hb 1 (right_mem_Icc.mpr zero_le_one))
  cases s <;> norm_num [polarity] at h <;> linarith

#print axioms growth
#print axioms no_growth

end DefinableGradient.Lift.Sample
