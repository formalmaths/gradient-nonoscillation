module

public import DefinableGradient.LiftBallRatio

/-! # Bounds for the transition and its inverse -/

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

/-- Lemma 4.11 (nri:pk:lift), μ=400p. -/
def mu := 400 * (C.m + 1 : ℝ)

/-- Lemma 4.11 (nri:pk:lift), R=4pμ². -/
def scale := 4 * (C.m + 1 : ℝ) * (mu C)^2

/-- Lemma 4.11 (nri:pk:lift, eq:lift-transition). The transition T(b,c). -/
def transition (E : Point C.m → Mat (C.m + 1)) (b c : Point C.m) := E c * (E b)⁻¹

/-- Lemma 4.11 (nri:pk:lift, eq:lift-triangular). The logarithmic
derivative of E in a base coordinate, scaled by the width. -/
def delta (E : Point C.m → Mat (C.m + 1)) (l : Fin C.m) (b : Point C.m) :=
  C.a b • (fderiv ℝ E b (EuclideanSpace.single l 1) * (E b)⁻¹)

/-- Lemma 4.11 (nri:pk:lift, eq:lift-transition). Transfer the two
gauge inequalities to the operator norm of the transition. -/
theorem transition_bound (hu : IsUnit (E b).det)
    (hl : ∀ v, (2 * Real.sqrt (C.m + 1 : ℝ))⁻¹ * gauge C b v ≤ ‖toEuclideanLin (E b) v‖)
    (hh : ∀ v, ‖toEuclideanLin (E c) v‖ ≤ Real.sqrt (C.m + 1 : ℝ) * gauge C c v)
    (hr : ∀ v, gauge C c v ≤ 200 * gauge C b v) :
    ‖transition C E b c‖ ≤ mu C := by
  let s := Real.sqrt (C.m + 1 : ℝ)
  have hs : 0 < s := by unfold s; positivity
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold mu; positivity)
  intro v
  let w := toEuclideanLin (E b)⁻¹ v
  have hw : toEuclideanLin (E b) w = v := by
    rw [show w = toEuclideanLin (E b)⁻¹ v from rfl,← Rotation.act_mul,mul_nonsing_inv _ hu,
      Rotation.act_one]
  have hg := (inv_mul_le_iff₀ (by positivity : 0 < 2*s)).mp (hl w)
  rw [hw] at hg
  change ‖toEuclideanLin (E c * (E b)⁻¹) v‖ ≤ _
  rw [Rotation.act_mul]
  calc
    _ ≤ s * (200 * (2 * s * ‖v‖)) := (hh w).trans (mul_le_mul_of_nonneg_left
      ((hr w).trans (mul_le_mul_of_nonneg_left hg (by norm_num))) hs.le)
    _ = 400 * s^2 * ‖v‖ := by ring
    _ = _ := by rw [show s^2 = (C.m + 1 : ℝ) from Real.sq_sqrt (by positivity)]; rfl

/-- Lemma 4.11 (nri:pk:lift, eq:lift-transition). The same argument
works in the reverse direction for the inverse matrix. -/
theorem transition_pair (hb : b ∈ C.U) (hc : c ∈ C.U) (hd : c ∈ Metric.closedBall b (C.a b))
    (hr : (C.a b)⁻¹ * C.a c ∈ Icc (1 / 2 : ℝ) 2)
    (h₁ : IsUnit (E b).det) (h₂ : IsUnit (E c).det)
    (h : ∀ x ∈ ({b,c} : Set (Point C.m)), ∀ v,
      (2 * Real.sqrt (C.m + 1 : ℝ))⁻¹ * gauge C x v ≤ ‖toEuclideanLin (E x) v‖ ∧
      ‖toEuclideanLin (E x) v‖ ≤ Real.sqrt (C.m + 1 : ℝ) * gauge C x v) :
    max ‖transition C E b c‖ ‖(transition C E b c)⁻¹‖ ≤ mu C := by
  have he : (transition C E b c)⁻¹ = transition C E c b := by
    apply inv_eq_left_inv
    unfold transition
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (E c)⁻¹,nonsing_inv_mul _ h₂,
      Matrix.one_mul,mul_nonsing_inv _ h₁]
  have hbc := gauge_ratio C hb hc hd hr
  have hh := h b (by simp)
  have hh' := h c (by simp)
  rw [he]
  exact max_le (transition_bound C h₁ (fun v ↦ (hh v).1) (fun v ↦ (hh' v).2)
    (fun v ↦ (hbc v).2)) (transition_bound C h₂ (fun v ↦ (hh' v).1) (fun v ↦ (hh v).2)
    (fun v ↦ (inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 200)).mp (hbc v).1))

#print axioms mu
#print axioms scale
#print axioms transition
#print axioms delta
#print axioms transition_bound
#print axioms transition_pair

end DefinableGradient.Lift.Sample
