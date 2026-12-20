module

public import DefinableGradient.AnnularChart
public import DefinableGradient.Rotation
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Involutivity and differential of the annular chart

Proposition 7.3 (nri:annular), equations eq:end-involution, eq:end-derivative
and eq:end-gradient.
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.AnnularEnd
variable {S : OMinimal} {n : ℕ+} {U : Set (Point n)} {M : Point n → Mat n}
  {J : Set ℝ} {θ : ℝ → Point n} {z : ℝ} (d : AnnularEnd S (n := n) U M J θ z)

/-- Proposition 7.3 (nri:annular), norm identity in eq:end-involution. -/
theorem φ_norm {y : Point n} (hy : y ∈ d.W) : ‖d.φ y‖ = ‖y‖ ^ d.v := by
  rcases d.hv with hv | hv
  · obtain ⟨hne, hφ, _⟩ := d.neg_chart hv y hy
    have h := euclideanChart_inv_norm (p := 0) hne
    rw [euclideanChart_off _ hne, sub_zero, show (-1 : ℝ) - 1 = -2 by norm_num] at h
    rw [hφ, hv, Real.rpow_neg_one, h]
  · rw [(d.pos_chart hv y).1, hv, Real.rpow_one]

/-- Proposition 7.3 (nri:annular), the chart is its own inverse. -/
theorem φ_invol {y : Point n} (hy : y ∈ d.W) : d.φ (d.φ y) = y := by
  by_cases h : d.v = 1
  · rw [(d.pos_chart h _).1, (d.pos_chart h _).1]
  have hn : y ≠ 0 := Or.resolve_left hy h
  obtain ⟨hne, he⟩ := euclideanChart_inverse hn d.hv
  rw [zero_add, euclideanChart_off _ hne, sub_zero, euclideanChart_off _ hn, sub_zero] at he
  rw [(d.chart _ (d.chartRange hy)).1, (d.chart _ hy).1]
  exact he

/-- Proposition 7.3 (nri:annular), Q is unchanged under the chart. -/
theorem Q_φ {y : Point n} (hy : y ∈ d.W) : d.Q (d.φ y) = d.Q y := by
  rcases d.hv with hv | hv
  · obtain ⟨hne, hφ, hq⟩ := d.neg_chart hv y hy
    have hn := norm_ne_zero_iff.mpr hne
    rw [(d.neg_chart hv _ (d.chartRange hy)).2.2, hq, d.φ_norm hy, hv,
      Real.rpow_neg_one, Real.inv_rpow (norm_nonneg _), hφ,
      Real.rpow_neg (norm_nonneg _), Real.rpow_two]
    ext i k
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      PiLp.smul_apply, smul_eq_mul]
    field_simp
  · rw [(d.pos_chart hv y).1]

/-- Proposition 7.3 (nri:annular), derivative in eq:end-derivative. -/
theorem φ_deriv {y : Point n} (hy : y ∈ d.W) :
    HasFDerivAt d.φ (‖y‖ ^ (d.v - 1) • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (d.Q y)) y := by
  rcases d.hv with hv | hv
  · obtain ⟨hne, _, hq⟩ := d.neg_chart hv y hy
    rw [hv, show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg (norm_nonneg _),
      Real.rpow_two]
    apply (Exterior.differentials hne _ hq).1.congr_of_eventuallyEq
    filter_upwards [d.open_W.mem_nhds hy] with x hx
    rw [(d.neg_chart hv x hx).2.1, Real.rpow_neg (norm_nonneg _), Real.rpow_two]
    rfl
  · rw [hv, (d.pos_chart hv y).2, sub_self, Real.rpow_zero, one_smul, map_one]
    apply (hasFDerivAt_id (𝕜 := ℝ) y).congr_of_eventuallyEq
    exact Eventually.of_forall fun x ↦ (d.pos_chart hv x).1

/-- Proposition 7.3 (nri:annular), the constant translation has zero derivative. -/
theorem j_deriv {y : Point n} (hy : y ∈ d.V) :
    HasFDerivAt d.j (‖y‖ ^ (d.v - 1) • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (d.Q y)) y :=
  (d.φ_deriv hy.1).const_add d.p

/-- Proposition 7.3 (nri:annular), eq:end-gradient. The chain rule and
symmetry of Q identify the Euclidean gradient of the oriented potential. -/
theorem G_gradient (ho : IsOpen U) {F : Point n → ℝ} (hf : ContDiffOn ℝ 1 F U)
    {y : Point n} (hy : y ∈ d.V) :
    gradient (d.G F) y = (z * ‖y‖ ^ (d.v - 1)) •
      Matrix.toEuclideanLin (d.Q y) (gradient F (d.j y)) := by
  have hd : DifferentiableAt ℝ F (d.j y) :=
    (hf.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hy.2)
  have hs : (Matrix.toEuclideanLin (d.Q y)).IsSymmetric := by
    apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, d.Q_symm y hy]
  apply HasGradientAt.gradient
  apply ((hd.hasGradientAt.hasFDerivAt.comp y (d.j_deriv hy)).const_smul z).congr_fderiv
  apply ContinuousLinearMap.ext
  intro w
  change z * ⟪gradient F (d.j y), ‖y‖ ^ (d.v - 1) • Matrix.toEuclideanLin (d.Q y) w⟫ =
    ⟪(z * ‖y‖ ^ (d.v - 1)) • Matrix.toEuclideanLin (d.Q y) (gradient F (d.j y)), w⟫
  rw [real_inner_smul_right, real_inner_smul_left, hs, mul_assoc]

#print axioms φ_norm
#print axioms φ_invol
#print axioms Q_φ
#print axioms φ_deriv
#print axioms j_deriv
#print axioms G_gradient

end DefinableGradient.AnnularEnd
