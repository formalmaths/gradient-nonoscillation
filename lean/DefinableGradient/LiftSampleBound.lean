module

public import DefinableGradient.LiftSampleIdentity

/-! # The two numerical estimates for sampled rows -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}

/-- Lemma 4.11 (nri:pk:lift, eq:lift-two-samples). Bound the
arbitrary sample before division by its weight denominator. -/
theorem raw_sample (hy : y ∈ C.annulus) (v : Point (C.m + 1))
    (i : Fin C.q) (z : Point (C.m + 1)) :
    |functional C i z (toEuclideanLin (C.proj y) v)| ≤
      ‖dObs C.f i z‖ * (C.a (base y) * ((1 + ‖displacement C (base y) z‖) * ‖v‖)) := by
  obtain ⟨_,hu,_,hs,_⟩ := annular C hy
  have ha := C.width.2.1 _ hu.1
  have hp : 0 < Lift.last y := hu.2
  have hb : ‖base v‖ ≤ ‖v‖ := by
    have h := Fourth.norm_first (fstCoord C.m 1 v) (Formula.last C.m 1 v)
    rwa [split_coords] at h
  have hl : ‖Lift.last v‖ ≤ ‖v‖ := PiLp.norm_apply_le _ _
  have he : ‖z - horizontal (base y)‖ = C.a (base y) * ‖displacement C (base y) z‖ := by
    rw [displacement,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,
      mul_inv_cancel_left₀ ha.ne']
  rw [sample C hu,← Real.norm_eq_abs]
  refine ((dObs C.f i z).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans ?_) (norm_nonneg _))
  rw [norm_smul,norm_smul,horizontal_norm,Real.norm_of_nonneg hp.le,he]
  refine (add_le_add (mul_le_mul hs hb (norm_nonneg _) ha.le)
    (mul_le_mul_of_nonneg_right hl (by positivity))).trans_eq ?_
  ring

/-- Lemma 4.11 (nri:pk:lift, eq:lift-two-samples). Retain the
displacement denominator and then estimate its ratio uniformly by two. -/
theorem other_sample (hy : y ∈ C.annulus) (v : Point (C.m + 1))
    (i : Fin C.q) (z : Point (C.m + 1)) :
    let t := ‖displacement C (base y) z‖
    weight C (base y) i z * |functional C i z (toEuclideanLin (C.proj y) v)| ≤
      (1 + t) * ‖v‖ / (1 + t^2)^2 ∧ (1 + t) * ‖v‖ / (1 + t^2)^2 ≤ 2 * ‖v‖ := by
  intro t
  have ha := C.width.2.1 _ (annular C hy).2.1.1
  have ht : 0 ≤ t := norm_nonneg _
  have hd : 0 < (1 + t^2)^2 := by positivity
  constructor
  · refine (mul_le_mul_of_nonneg_left (raw_sample C hy v i z)
      (weight_bounds C (annular C hy).2.1.1 i z).1.1.le).trans ?_
    change ((1 + t^2)^2)⁻¹ / (1 + C.a (base y) * ‖dObs C.f i z‖) *
      (‖dObs C.f i z‖ * (C.a (base y) * ((1 + t) * ‖v‖))) ≤ _
    field_simp
    nlinarith [mul_nonneg ht (norm_nonneg v),norm_nonneg v]
  · have h₁ : 1 + t ≤ 2 * (1 + t^2)^2 := by nlinarith [sq_nonneg (t^2),sq_nonneg (t-1)]
    rw [div_le_iff₀ hd]
    exact (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans_eq (by ring)

/-- Lemma 4.11 (nri:pk:lift, eq:lift-two-samples). At the observation
point the two denominator factors are at most four and two. -/
theorem self_weight (hy : y ∈ C.annulus) (i : Fin C.q) :
    1 ≤ 8 * weight C (base y) i y := by
  have h := annular C hy
  have ha := C.width.2.1 _ h.2.1.1
  have h₁ : (1 + ‖displacement C (base y) y‖^2)^2 ≤ 4 := by
    have h₂ := pow_le_one₀ (norm_nonneg _) h.2.2.2.2 (n := 2)
    nlinarith [sq_nonneg ‖displacement C (base y) y‖]
  have h₂ : 1 + C.a (base y) * ‖dObs C.f i y‖ ≤ 2 := by linarith [C.controlled y hy i]
  rw [weight,div_eq_mul_inv,← mul_inv,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
  exact (mul_le_mul h₁ h₂ (by positivity) (by norm_num)).trans_eq (by norm_num)

#print axioms raw_sample
#print axioms other_sample
#print axioms self_weight

end DefinableGradient.Lift.Sample
