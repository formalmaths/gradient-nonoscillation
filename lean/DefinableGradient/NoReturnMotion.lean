module

public import DefinableGradient.NoReturnVariation
public import DefinableGradient.NoReturnError

/-! # Normal-row error and physical motion -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Barrier.NoReturn
open NormalChart OMinimal Formula Minimum

open Matrix
variable (C : Normal) {b : Point C.m} {y : Point C.k}

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:row-error), first line. Split the row difference
at Nᵀ M(P) DΦ(b,y), before estimating the metric difference. -/
theorem row_split (hb : b ∈ base C) (hy : ‖y‖ ≤ radius C b) :
    ‖row C b y - row C b 0‖ ≤
      ‖C.N b‖ * speed C b * ‖C.M (chartMap C (concatenate b y)) - C.M (C.P b)‖ +
      ‖C.N b‖ * ‖C.M (C.P b)‖ * ‖fderiv ℝ C.N b‖ * ‖y‖ := by
  let A := (C.N b)ᵀ
  let M := C.M (chartMap C (concatenate b y))
  let P := C.M (C.P b)
  let D := derMatrix C (concatenate b y)
  let D₀ := derMatrix C (concatenate b 0)
  have ha : ‖A‖ = ‖C.N b‖ := by
    rw [show A = (C.N b)ᵀ from rfl,← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose]
  have he : row C b y - row C b 0 = A * (M-P) * D + A * P * (D-D₀) := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sub,sub_add_sub_cancel,row,row,chart_zero C b hb]
  have hd : ‖D‖ ≤ speed C b := (((speed_data C).2.2 b hb).2 y hy).2
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (l2_opNorm_mul _ _).trans ((mul_le_mul (l2_opNorm_mul A (M-P)) hd
      (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [ha,mul_right_comm]
  · have hf := fiber_derivative C (radius_ball C b hb y hy).1
    refine (l2_opNorm_mul _ _).trans ((mul_le_mul (l2_opNorm_mul A P) hf
      (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [ha,← mul_assoc]

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:row-error), second line. Cancellation uses V ≥ 1. -/
theorem row_error (hb : b ∈ base C) (hy : ‖y‖ ≤ radius C b) :
    ‖row C b y - row C b 0‖ ≤ (speed C b)⁻¹ * err C b * ‖y‖ := by
  have hv := zero_lt_one.trans_le ((speed_data C).2.2 b hb).1
  have hm := mul_le_mul_of_nonneg_left (fiber_metric C hb hy)
    (mul_nonneg (norm_nonneg (C.N b)) hv.le)
  refine (row_split C hb hy).trans ((add_le_add_left hm _).trans ?_)
  unfold err
  rw [mul_add,mul_one,← mul_assoc _ (speed C b * ‖C.N b‖),← mul_assoc (speed C b)⁻¹ (speed C b),
    inv_mul_cancel₀ hv.ne',one_mul,add_mul]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  exact le_of_eq (by ring)

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:physical-motion), including the equality with the
row difference evaluated on the field. -/
theorem physical_motion (hb : b ∈ base C) (hy : ‖y‖ ≤ radius C b) :
    let z := concatenate b y
    ‖fstCoord C.m C.k.val (field C z)‖ ≤ speed C b ∧
    ‖last C.m C.k.val (field C z) + gradient (fun v ↦ potential C (concatenate b v)) y‖ =
      ‖toEuclideanLin (row C b 0 - row C b y) (field C z)‖ ∧
    ‖toEuclideanLin (row C b 0 - row C b y) (field C z)‖ ≤ err C b * ‖y‖ := by
  intro z
  obtain ⟨h₁,h₂⟩ := (speed_data C).2.2 b hb
  have hv := zero_lt_one.trans_le h₁
  have hf : ‖field C z‖ ≤ speed C b := (h₂ y hy).1
  refine ⟨?_,?_,?_⟩
  · exact (Fourth.norm_first _ _).trans ((congrArg norm (split_coords (field C z))).trans_le hf)
  · rw [map_sub,LinearMap.sub_apply,row_zero C b hb,row_field C (radius_ball C b hb y hy).1,
      sub_neg_eq_add]
  · have hr := row_error C hb hy
    rw [norm_sub_rev] at hr
    refine (chart_action_bound _ _).trans ((mul_le_mul hr hf (norm_nonneg _)
      ((norm_nonneg _).trans hr)).trans_eq ?_)
    rw [mul_right_comm, mul_right_comm _ _ (speed C b),inv_mul_cancel₀ hv.ne',one_mul]

#print axioms row_split
#print axioms row_error
#print axioms physical_motion

end DefinableGradient.Barrier.NoReturn
