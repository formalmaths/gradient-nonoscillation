module

public import DefinableGradient.LiftRowsData

/-! # Bounds for weighted scalar rows at a fixed base -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}

/-- Lemma 4.11 (nri:pk:lift). The inclusion preserves norms. -/
theorem horizontal_norm {m : ℕ} (x : Point m) : ‖horizontal x‖ = ‖x‖ := by
  change ‖concatenate x (0 : Point 1)‖ = _
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),Fourth.norm_cat]
  simp

/-- Lemma 4.11 (nri:pk:lift). Evaluate the unweighted functional. -/
theorem action (i : Fin C.q) (z v : Point (C.m + 1)) :
    functional C i z v = dObs C.f i z (horizontal (base v) + Lift.last v • z) := rfl

/-- Lemma 4.11 (nri:pk:lift). The first operator estimate, by the
triangle inequality and the two coordinate contractions. -/
theorem functional_bound (i : Fin C.q) (z : Point (C.m + 1)) :
    ‖functional C i z‖ ≤ (1 + ‖z‖) * ‖dObs C.f i z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hb : ‖base v‖ ≤ ‖v‖ := by
    have h := Fourth.norm_first (fstCoord C.m 1 v) (Formula.last C.m 1 v)
    rwa [split_coords] at h
  have hs : ‖Lift.last v‖ ≤ ‖v‖ := PiLp.norm_apply_le _ _
  rw [action]
  refine ((dObs C.f i z).le_opNorm _).trans ?_
  calc
    _ ≤ ‖dObs C.f i z‖ * (‖v‖ + ‖v‖ * ‖z‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_add_le _ _).trans ?_
      rw [horizontal_norm,norm_smul]
      exact add_le_add hb (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
    _ = _ := by ring

/-- Lemma 4.11 (nri:pk:lift, eq:lift-weight). The range of the weight
and cancellation of the possibly unbounded differential. -/
theorem weight_bounds (hb : b ∈ C.U) (i : Fin C.q) (z : Point (C.m + 1)) :
    weight C b i z ∈ Ioc (0 : ℝ) 1 ∧
      weight C b i z * ‖dObs C.f i z‖ ≤ (C.a b)⁻¹ := by
  have ha := C.width.2.1 b hb
  have h₁ : ((1 + ‖displacement C b z‖^2)^2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _)))
  have h₂ : 1 ≤ 1 + C.a b * ‖dObs C.f i z‖ := le_add_of_nonneg_right (by positivity)
  have hp := zero_lt_one.trans_le h₂
  unfold weight
  refine ⟨⟨by positivity,(div_le_one hp).mpr (h₁.trans h₂)⟩,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hp,inv_mul_eq_div (C.a b),le_div_iff₀ ha]
  have h := mul_le_of_le_one_left (norm_nonneg (dObs C.f i z)) h₁
  linarith only [mul_le_mul_of_nonneg_right h ha.le]

/-- Lemma 4.11 (nri:pk:lift). Boundedness of the rows at each fixed
base point uses only boundedness of the open observation domain. -/
theorem rows_bound (hb : b ∈ C.U) : ∃ K, 0 ≤ K ∧ ∀ r ∈ rows C b, ‖r‖ ≤ K := by
  obtain ⟨M,hM⟩ := C.obsDomain.2.1.exists_norm_le
  have ha := C.width.2.1 b hb
  refine ⟨(1 + |M|) * (C.a b)⁻¹,by positivity,?_⟩
  rintro _ ⟨i,z,hz,rfl⟩
  obtain ⟨hw,hd⟩ := weight_bounds C hb i z
  rw [weighted,norm_smul,Real.norm_of_nonneg hw.1.le,LinearIsometryEquiv.norm_map]
  refine (mul_le_mul_of_nonneg_left (functional_bound C i z) hw.1.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul (add_le_add_right ((hM _ hz).trans (le_abs_self _)) _) hd
    (mul_nonneg hw.1.le (norm_nonneg _)) (by positivity)

#print axioms horizontal_norm
#print axioms action
#print axioms functional_bound
#print axioms weight_bounds
#print axioms rows_bound

end DefinableGradient.Lift.Sample
