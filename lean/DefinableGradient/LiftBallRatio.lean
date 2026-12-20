module

public import DefinableGradient.LiftBall

/-! # Weight and gauge ratios on the width ball -/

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

/-- Lemma 4.11 (nri:pk:lift, eq:lift-ratio). Each displacement
factor grows by at most nine before squaring. The remaining factor
grows by at most two. -/
theorem weight_compare (hb : b ∈ C.U) (hc : c ∈ C.U)
    (ha : C.a c ≤ 2 * C.a b) (z : Point (C.m + 1))
    (hd : ‖displacement C c z‖ ≤ 2 * (1 + ‖displacement C b z‖)) (i : Fin C.q) :
    weight C b i z ≤ 200 * weight C c i z := by
  have h₁ := C.width.2.1 b hb
  have h₂ := C.width.2.1 c hc
  let x := ‖displacement C b z‖
  let y := ‖displacement C c z‖
  let d := ‖dObs C.f i z‖
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hp : 0 ≤ d := norm_nonneg _
  have he : 1 + y^2 ≤ 9 * (1 + x^2) := by
    have h : y ≤ 2 * (1 + x) := hd
    nlinarith [pow_le_pow_left₀ hy h 2,sq_nonneg (x-1),sq_nonneg x]
  have hf : 1 + C.a c * d ≤ 2 * (1 + C.a b * d) := by
    linarith [mul_le_mul_of_nonneg_right ha hp]
  change ((1 + x^2)^2)⁻¹ / (1 + C.a b * d) ≤ 200 * (((1 + y^2)^2)⁻¹ / (1 + C.a c * d))
  rw [div_eq_mul_inv,← mul_inv,div_eq_mul_inv,← mul_inv,← one_div,← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ (9 * (1 + x^2))^2 * (2 * (1 + C.a b * d)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) he _) hf (by positivity) (by positivity)
    _ = 162 * ((1 + x^2)^2 * (1 + C.a b * d)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- Lemma 4.11 (nri:pk:lift, eq:lift-ratio). The ratio in both
directions, for all indices and all sample points at once. -/
theorem weight_ratio (hb : b ∈ C.U) (hc : c ∈ C.U) (hd : c ∈ Metric.closedBall b (C.a b))
    (hr : (C.a b)⁻¹ * C.a c ∈ Icc (1 / 2 : ℝ) 2) (i : Fin C.q) (z : Point (C.m + 1)) :
    (weight C b i z)⁻¹ * weight C c i z ∈ Icc (200 : ℝ)⁻¹ 200 := by
  have ha := C.width.2.1 _ hb
  have hw := (weight_bounds C hb i z).1.1
  obtain ⟨h,h'⟩ := displacements C hb hc hd hr z
  constructor
  · rw [le_inv_mul_iff₀ hw,mul_comm _ (200 : ℝ)⁻¹,inv_mul_le_iff₀ (by norm_num)]
    exact weight_compare C hb hc (by linarith [(inv_mul_le_iff₀ ha).mp hr.2]) z h i
  rw [inv_mul_le_iff₀ hw,mul_comm _ (200 : ℝ)]
  exact weight_compare C hc hb (by linarith [(le_inv_mul_iff₀ ha).mp hr.1]) z h' i

/-- Lemma 4.11 (nri:pk:lift, after eq:lift-ratio). The pointwise
weight comparison passes to the supremum over the same indices and O. -/
theorem gauge_le (hb : b ∈ C.U) (hc : c ∈ C.U)
    (hw : ∀ i z, weight C b i z ≤ 200 * weight C c i z) (v : Point (C.m + 1)) :
    gauge C b v ≤ 200 * gauge C c v := by
  apply csSup_le ((gauge_data C hb v).1.image _)
  rintro _ ⟨_,⟨i,z,hz,rfl⟩,rfl⟩
  have h := (gauge_data C hc v).2.2 _ ⟨i,z,hz,rfl⟩
  rw [evaluation C hc] at h
  refine (evaluation C hb i z v).trans_le ?_
  refine (mul_le_mul_of_nonneg_right (hw i z) (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- Lemma 4.11 (nri:pk:lift, after eq:lift-ratio). Both inequalities
for the gauges on the unit width ball. -/
theorem gauge_ratio (hb : b ∈ C.U) (hc : c ∈ C.U) (hd : c ∈ Metric.closedBall b (C.a b))
    (hr : (C.a b)⁻¹ * C.a c ∈ Icc (1 / 2 : ℝ) 2) (v : Point (C.m + 1)) :
    (200 : ℝ)⁻¹ * gauge C b v ≤ gauge C c v ∧ gauge C c v ≤ 200 * gauge C b v := by
  have h := weight_ratio C hb hc hd hr
  constructor
  · rw [inv_mul_le_iff₀ (by norm_num)]
    apply gauge_le C hb hc
    intro i z
    have h' := (le_inv_mul_iff₀ (weight_bounds C hb i z).1.1).mp (h i z).1
    rwa [mul_comm _ (200 : ℝ)⁻¹,inv_mul_le_iff₀ (by norm_num)] at h'
  apply gauge_le C hc hb
  intro i z
  rw [mul_comm]
  exact (inv_mul_le_iff₀ (weight_bounds C hb i z).1.1).mp (h i z).2

#print axioms weight_compare
#print axioms weight_ratio
#print axioms gauge_le
#print axioms gauge_ratio

end DefinableGradient.Lift.Sample
