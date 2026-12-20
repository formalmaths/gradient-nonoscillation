module

public import DefinableGradient.ExceptionalProfileBounds
public import DefinableGradient.FootBound

/-! # The visit in horizontal coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ExceptionalProfile
open Matrix OMinimal Formula Minimum Time FrameRows

variable (C : Width) {O : Set (Point C.m)} {K H : ℝ} {A : Mat C.k}
  {R : Matrix (Fin C.k) (Fin C.m) ℝ}
  {b : ℝ → Point C.m} {ζ : ℝ → Point C.k}

open Visits

/-- Lemma 3.35(ii) (nri:r3:good, eq:s3-horizontal). The coordinate
identity on a bounded profile and the horizontal displacement bound. -/
theorem horizontal (hO : O ∈ C.family) (h : ∀ y ∈ O,
      K * ‖C.N y‖ + ‖jacobian C.h y‖ + ‖vertical C y‖ + ‖(vertical C y)⁻¹‖ ≤ H)
    (hx : ∀ t ∈ C.J, concatenate (b t) (ζ t) = C.x t)
    {t} (ht : t ∈ C.𝓙) (ho : C.B t ∈ O) (hu : ‖profile C t‖ ≤ K) :
    b t ∈ Metric.closedBall (C.B t) (H * C.a (C.B t)) ∧
    ζ t - C.h (C.B t) = C.a (C.B t) • toEuclideanLin (vertical C (C.B t)) (profile C t) +
      toEuclideanLin (jacobian C.h (C.B t)) (b t - C.B t) := by
  have hv : C.x t ∈ C.V := (show t ∈ C.J ∩ C.x ⁻¹' C.V from C.visits.2 ▸ ht).2
  have hi := C.chart.2.2.2.2.2 hv
  obtain ⟨hp,he⟩ := C.coords t ht
  rw [← he,C.expression _ hp] at hi
  have ha := C.width.2.1 _ (hO.1 ho)
  have hn : C.a (C.B t) • profile C t = C.n t :=
    smul_inv_smul₀ ha.ne' _
  have hc : concatenate (b t - C.B t) (ζ t - C.h (C.B t)) =
      toEuclideanLin (C.N (C.B t)) (C.n t) := by
    erw [← Fourth.cat_sub,hx _ (C.time.domain C.visits.1 ht),← C.position.2 _ (hO.1 ho)]
    exact sub_eq_of_eq_add' hi.symm
  constructor
  · rw [Metric.mem_closedBall,dist_eq_norm]
    have hb : K * ‖C.N (C.B t)‖ ≤ H := by
      linarith [h _ ho,norm_nonneg (jacobian C.h (C.B t)),norm_nonneg (vertical C (C.B t)),
        norm_nonneg ((vertical C (C.B t))⁻¹)]
    calc
      _ ≤ ‖concatenate (b t - C.B t) (ζ t - C.h (C.B t))‖ := Fourth.norm_first _ _
      _ = ‖toEuclideanLin (C.N (C.B t)) (C.n t)‖ := congrArg norm hc
      _ ≤ ‖C.N (C.B t)‖ * ‖C.n t‖ := l2_opNorm_mulVec _ (C.n t).ofLp
      _ ≤ ‖C.N (C.B t)‖ * (C.a (C.B t) * K) := by
        rw [← hn,norm_smul,Real.norm_of_nonneg ha.le]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu ha.le) (norm_nonneg _)
      _ = K * ‖C.N (C.B t)‖ * C.a (C.B t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb ha.le
  · erw [split_action (C.N (C.B t)) (C.n t)] at hc
    have heq := congrArg (unpack C.m C.k.val) hc
    rw [unpack_cat,unpack_cat,Prod.mk.injEq] at heq
    rw [← map_smul,hn,heq.1,heq.2]
    change _ = toEuclideanLin (lower C.m C.k.val (C.N (C.B t)) -
      jacobian C.h (C.B t) * upper C.m C.k.val (C.N (C.B t))) (C.n t) + _
    rw [map_sub,LinearMap.sub_apply,rectangular_action,sub_add_cancel]

#print axioms horizontal

end DefinableGradient.NormalChart.ExceptionalProfile
