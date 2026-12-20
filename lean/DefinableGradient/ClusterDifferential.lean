module

public import DefinableGradient.ClusterData
public import DefinableGradient.Rotation
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The compressed potential and its dissipation

Lemma 7.2 (lem:open-cluster). The metric need not be continuous, and the
positive scalar clock has no lower or upper bound in the argument.
-/

@[expose] public section
noncomputable section
open Set Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Cluster

variable {n : ℕ}

/-- Lemma 7.2 (lem:open-cluster), eq:cluster-potential. The potential H
takes values strictly between −1 and 1. -/
theorem H_range (F : Point n → ℝ) (x : Point n) : H F x ∈ Ioo (-1 : ℝ) 1 := by
  have hp : 0 < Real.sqrt (1 + F x ^ 2) := by positivity
  change -1 < H F x ∧ H F x < 1
  rw [← abs_lt, H, abs_div, abs_of_pos hp, div_lt_one hp, Real.lt_sqrt (abs_nonneg _), sq_abs]
  exact lt_add_of_pos_left _ zero_lt_one

/-- Lemma 7.2 (lem:open-cluster), eq:cluster-potential. -/
theorem weight_pos (F : Point n → ℝ) (x : Point n) : 0 < weight F x := by
  unfold weight
  positivity

/-- Lemma 7.2 (lem:open-cluster), smoothness of the compression. -/
theorem regular (F : Point n → ℝ) {U : Set (Point n)}
    (hf : ContDiffOn ℝ 1 F U) : ContDiffOn ℝ 1 (H F) U := by
  have hs : ContDiffOn ℝ 1 (fun x ↦ 1 + F x ^ 2) U := contDiffOn_const.add (hf.pow 2)
  have hp (x : Point n) : 0 < 1 + F x ^ 2 := by positivity
  exact hf.div (hs.sqrt (fun x _ ↦ (hp x).ne'))
    (fun x _ ↦ (Real.sqrt_pos_of_pos (hp x)).ne')

/-- Lemma 7.2 (lem:open-cluster), the scalar derivative in eq:cluster-potential. -/
theorem scalar_deriv (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s / Real.sqrt (1 + s ^ 2))
      ((Real.sqrt (1 + x ^ 2))⁻¹ ^ 3) x := by
  have hp : 0 < 1 + x ^ 2 := by positivity
  have hq : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos_of_pos hp
  have hd : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id' x).pow 2).const_add 1
  apply ((hasDerivAt_id' x).div (hd.sqrt hp.ne') hq.ne').congr_deriv
  field_simp
  nlinarith [Real.sq_sqrt hp.le]

/-- Lemma 7.2 (lem:open-cluster), the chain rule for the compressed gradient. -/
theorem H_gradient {F : Point n → ℝ} {x : Point n} (hd : DifferentiableAt ℝ F x) :
    gradient (H F) x = weight F x • gradient F x := by
  apply HasGradientAt.gradient
  apply ((scalar_deriv (F x)).comp_hasFDerivAt x hd.hasGradientAt.hasFDerivAt).congr_fderiv
  apply ContinuousLinearMap.ext
  intro w
  change weight F x * ⟪gradient F x, w⟫ = ⟪weight F x • gradient F x, w⟫
  rw [real_inner_smul_left]

/-- Lemma 7.2 (lem:open-cluster), strict positivity of the quadratic form
of a symmetric positive definite matrix on nonzero vectors. -/
theorem quadratic_pos {A : Mat n} (ha : A.PosDef) {x : Point n} (hx : x ≠ 0) :
    0 < ⟪x, toEuclideanLin A x⟫ := by
  have he : x.ofLp ≠ 0 := fun h ↦ hx (congrArg (WithLp.toLp 2) h)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact ha.dotProduct_mulVec_pos he

variable {U : Set (Point n)} {F : Point n → ℝ} {M : Point n → Mat n}
  {ρ : ℝ → ℝ} {θ : ℝ → Point n} {J : Set ℝ}

/-- Lemma 7.2 (lem:open-cluster), positivity of q using the arbitrary positive clock. -/
theorem q_pos (h : OpenClockFlow J U F M ρ θ) {t : ℝ} (ht : t ∈ J) :
    0 < q F θ ρ t :=
  mul_pos (inv_pos.mpr (h.2.2.2.2.1 t ht)) (weight_pos _ _)

/-- Lemma 7.2 (lem:open-cluster), eq:cluster-dissipation. Substitute the
clocked flow into the chain rule and cancel the invertible metric. -/
theorem signed_gradient (ho : IsOpen U) (hf : ContDiffOn ℝ 1 F U) (hm : MetricValues U M)
    (h : OpenClockFlow J U F M ρ θ) {t : ℝ} (ht : t ∈ J) :
    gradient (H F) (θ t) = -q F θ ρ t • toEuclideanLin (M (θ t)) (deriv θ t) := by
  obtain ⟨_, _, _, _, hr, _, hh, hd⟩ := h
  have hF := (hf.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds (hh ht))
  have hdet := (hm _ (hh ht)).2.det_pos
  rw [H_gradient hF, (hd t ht).deriv, metricGradient, map_smul, ← Rotation.act_mul,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet.ne'), Rotation.act_one, smul_smul,
    neg_mul_neg, q, mul_comm (ρ t)⁻¹, mul_assoc, inv_mul_cancel₀ (hr t ht).ne', mul_one]

/-- Lemma 7.2 (lem:open-cluster), eq:cluster-dissipation, including
nonnegativity of the energy loss. -/
theorem loss (ho : IsOpen U) (hf : ContDiffOn ℝ 1 F U) (hm : MetricValues U M)
    (h : OpenClockFlow J U F M ρ θ) {t : ℝ} (ht : t ∈ J) :
    -deriv (gap F θ J) t = q F θ ρ t * ⟪deriv θ t, toEuclideanLin (M (θ t)) (deriv θ t)⟫ ∧
    0 ≤ -deriv (gap F θ J) t := by
  have hq := q_pos h ht
  have hs := signed_gradient ho hf hm h ht
  obtain ⟨_, _, _, _, _, _, hh, hd⟩ := h
  have hH := ((regular F hf).differentiableOn one_ne_zero).differentiableAt
    (ho.mem_nhds (hh ht))
  have ht' : HasDerivAt θ (deriv θ t) t := (hd t ht).differentiableAt.hasDerivAt
  have he : deriv (gap F θ J) t = ⟪gradient (H F) (θ t), deriv θ t⟫ :=
    ((hH.hasGradientAt.hasFDerivAt.comp_hasDerivAt t ht').sub_const (level F θ J)).deriv
  rw [he, hs, real_inner_smul_left, neg_mul, neg_neg, real_inner_comm]
  refine ⟨rfl, mul_nonneg hq.le ?_⟩
  by_cases h0 : deriv θ t = 0
  · simp [h0]
  · exact (quadratic_pos (hm _ (hh ht)).2 h0).le

#print axioms H_range
#print axioms weight_pos
#print axioms regular
#print axioms scalar_deriv
#print axioms H_gradient
#print axioms quadratic_pos
#print axioms q_pos
#print axioms signed_gradient
#print axioms loss

end DefinableGradient.Cluster

