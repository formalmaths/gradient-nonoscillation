module

public import DefinableGradient.AnnulusQuotient

/-! # All derivative estimates on the annulus -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Annulus
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) {q : ℕ+} {j : Point (C.m + 1) → Point q}
    {D G : Set ℝ} {O E Z : Set (Point (C.m + 1))}
    {A W : Set (Point C.m)} {a : Point C.m → ℝ}
    {b : Point C.m} {v : ℝ}

/-- Lemma 4.9 (lem:annulus-transfer, eq:annulus-gradient).
Combine division and the exact quotient norm, then use the derivative
bound on W to compare the two powers of 1+v². -/
theorem last_gradient (j : Point (C.m + 1) → Point q) (ho : IsOpen O)
    (hp : ∀ y ∈ O, 0 < a (base y)) (hc : ContDiffOn ℝ 1 (quotient a) O)
    (hy : pair b (v * a b) ∈ O) (ha : 0 < a b) (hd : DifferentiableAt ℝ a b)
    (hw : ‖fderiv ℝ a b‖ ≤ 1) :
    let y := pair b (v * a b)
    let r := Real.sqrt (1 + v^2 * ‖fderiv ℝ a b‖^2) / (1 + v^2) ^ (3 / 2 : ℝ)
    a b * ‖dObs (list C j a) (Fin.last _) y‖ = r ∧ r ≤ 1 := by
  intro y r
  have he : quotient a y = v := by
    rw [quotient,(projections _ _).1,(projections _ _).2]
    field_simp
  have h := division C j a ho hp _ (fun _ _ ↦ rfl) _ hc (fun _ _ ↦ rfl) y hy
  rw [he] at h
  have h₁ : 1 ≤ 1 + v^2 := le_add_of_nonneg_right (sq_nonneg _)
  have h₂ : 0 < (1 + v^2) ^ (3 / 2 : ℝ) := by positivity
  constructor
  · have hn := quotient_norm ha hd v
    rw [h,norm_smul,Real.norm_of_nonneg h₂.le] at hn
    apply (eq_div_iff h₂.ne').mpr
    rw [mul_assoc,mul_comm _ ((1 + v^2) ^ (3 / 2 : ℝ))]
    exact hn
  apply (div_le_iff₀ h₂).mpr
  rw [one_mul]
  calc
    _ ≤ Real.sqrt (1 + v^2) := by
      apply Real.sqrt_le_sqrt
      exact add_le_add_right (mul_le_of_le_one_right (sq_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hw)) _
    _ ≤ _ := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)

/-- Lemma 4.9 (lem:annulus-transfer, eq:annulus-gradient). The first
l components are unchanged. Show both intermediate bounds for them
and combine with the final component estimate. -/
theorem gradient_bound (ho : IsOpen O) (hp : ∀ y ∈ O, 0 < a (base y))
    (hc : ContDiffOn ℝ 1 (quotient a) O)
    (hy : pair b (v * a b) ∈ O) (ha : 0 < a b) (hd : DifferentiableAt ℝ a b)
    (hw : ‖fderiv ℝ a b‖ ≤ 1) (hv : v ∈ Icc (3 / 5 : ℝ) (9 / 10))
    (ht : ∀ i, Lift.last (pair b (v * a b)) *
      ‖dObs (input C j) i (pair b (v * a b))‖ < 1 / 2) :
    ∀ i, a b * ‖dObs (list C j a) i (pair b (v * a b))‖ ≤ 1 := by
  intro i
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · have h := last_gradient C j ho hp hc hy ha hd hw
    exact h.1.trans_le h.2
  have he : dObs (list C j a) k.castSucc = dObs (input C j) k := by
    have he' : (fun z ↦ list C j a z k.castSucc) = (fun z ↦ input C j z k) :=
      funext fun z ↦ Fin.append_left (input C j z).ofLp (singletonCoord (height a z)).ofLp k
    rw [dObs,he']
    rfl
  rw [he]
  have h := ht k
  rw [(projections _ _).2] at h
  have hv' : 0 < v := lt_of_lt_of_le (by norm_num) hv.1
  have hl : a b * ‖dObs (input C j) k (pair b (v * a b))‖ ≤ (2 * v)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by positivity)]
    linarith
  have hu : (2 * v)⁻¹ ≤ 5 / 6 := by
    rw [← one_div,div_le_iff₀ (by positivity)]
    linarith [hv.1]
  exact (hl.trans hu).trans (by norm_num)

#print axioms last_gradient
#print axioms gradient_bound

end DefinableGradient.Lift.Annulus
