module

public import DefinableGradient.LiftSampleBound

/-! # Uniform control of the lifted operator and each observation -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}

/-- Lemma 4.11 (nri:pk:lift, eq:lift-two-samples). The evaluation of
a weighted row is the positive weight times the absolute sample. -/
theorem evaluation (hb : b ∈ C.U) (i : Fin C.q) (z v : Point (C.m + 1)) :
    |⟪weighted C b i z,v⟫| = weight C b i z * |functional C i z v| := by
  rw [weighted,real_inner_smul_left,toDual_symm_apply,abs_mul,
    abs_of_pos (weight_bounds C hb i z).1.1]

/-- Lemma 4.11 (nri:pk:lift, eq:lift-two-samples). Take the supremum
over O for one inequality and use z=y for the other. -/
theorem two_samples (hy : y ∈ C.annulus) (v : Point (C.m + 1)) :
    let w := toEuclideanLin (C.proj y) v
    gauge C (base y) w ≤ 2 * ‖v‖ ∧
    ∀ i, Lift.last y * |dObs C.f i y v| ≤ 8 * gauge C (base y) w := by
  intro w
  have hb := (annular C hy).2.1.1
  obtain ⟨hne,_,hs⟩ := gauge_data C hb w
  constructor
  · apply csSup_le (hne.image _)
    rintro _ ⟨_,⟨i,z,_,rfl⟩,rfl⟩
    have h := other_sample C hy v i z
    exact (evaluation C hb i z w).trans_le (h.1.trans h.2)
  intro i
  have hi := hs _ ⟨i,y,(annular C hy).1,rfl⟩
  rw [evaluation C hb] at hi
  rw [self_sample C hy]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 8))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _) (self_weight C hy i)

/-- Lemma 4.11 (nri:pk:lift, immediately after eq:lift-two-samples).
The operator bound of (i) and every scalar comparison of (ii)
with κ=16√p for the selected factor. -/
theorem cover_at (hy : y ∈ C.annulus) (hY : Y ∈ matrices C (base y))
    (hh : maximumDet C (base y) ≤ 2 * |Y.det|)
    {E : Mat (C.m + 1)} (he : Eᵀ * E = Yᵀ * Y) :
    ‖E * C.proj y‖ ≤ C.κ ∧ ∀ v i, Lift.last y * |dObs C.f i y v| ≤
      C.κ * ‖toEuclideanLin (E * C.proj y) v‖ := by
  let s := Real.sqrt (C.m + 1 : ℝ)
  have hs : 0 < s := by unfold s; positivity
  have hb := (annular C hy).2.1.1
  have h (v : Point (C.m + 1)) := gauge_comparison C hb hY hh he (toEuclideanLin (C.proj y) v)
  constructor
  · rw [l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (by unfold DataLift.κ; positivity)
    intro v
    change ‖toEuclideanLin (E * C.proj y) v‖ ≤ 16 * s * ‖v‖
    rw [Rotation.act_mul,(h v).2.1]
    refine (h v).2.2.trans ((mul_le_mul_of_nonneg_left (two_samples C hy v).1 hs.le).trans ?_)
    nlinarith [mul_nonneg hs.le (norm_nonneg v)]
  intro v i
  have h₁ := (inv_mul_le_iff₀ (by positivity : 0 < 2 * s)).mp (h v).1
  rw [Rotation.act_mul]
  exact ((two_samples C hy v).2 i).trans
    ((mul_le_mul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 8)).trans_eq (by
      change 8 * (2 * s * _) = 16 * s * _
      ring))

#print axioms evaluation
#print axioms two_samples
#print axioms cover_at

end DefinableGradient.Lift.Sample
