module

public import DefinableGradient.FrameSmooth
public import DefinableGradient.InverseBlock
import Mathlib.Tactic.Linarith

/-! # Recovering weighted operator derivatives from coordinate bounds -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Time Formula Minimum OMinimal

namespace FrameSmooth
variable {a d m n : ℕ} {U : Set (Point m)}

theorem pack_bounded {N : Point m → Matrix (Fin a) (Fin d) ℝ}
    {C : ℝ} (hC : ∀ u ∈ U, ‖N u‖ ≤ C) :
    Bornology.IsBounded ((flatten ∘ N) '' U) := by
  let T := pack a d
  apply (Metric.isBounded_closedBall (x := 0) (r := ‖T‖ * C)).subset
  rintro _ ⟨u,hu,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (T.le_opNorm (N u)).trans (mul_le_mul_of_nonneg_left (hC u hu) (norm_nonneg _))

theorem jac_norm (P : Point m → Point a) (u : Point m) :
    ‖jacobian P u‖ = ‖fderiv ℝ P u‖ := by
  rw [l2_opNorm_def]
  change ‖(toEuclideanLin (jacobian P u)).toContinuousLinearMap‖ = _
  rw [jacobian, LinearEquiv.apply_symm_apply]
  rfl

theorem pack_regular {j : ℕ} {N : Point m → Matrix (Fin a) (Fin d) ℝ}
    (hc : ContDiffOn ℝ j N U) : ContDiffOn ℝ j (flatten ∘ N) U :=
  (pack a d).contDiff.comp_contDiffOn hc

theorem pack_jac_regular {j : ℕ} {P : Point m → Point a} (ho : IsOpen U)
    (hc : ContDiffOn ℝ (j + 1 : ℕ) P U) :
    ContDiffOn ℝ j (flatten ∘ jacobian P) U := by
  let A : (Point m →L[ℝ] Point a) →L[ℝ] Matrix (Fin a) (Fin m) ℝ :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).symm.toLinearMap
      |>.toContinuousLinearMap
  have hf : ContDiffOn ℝ j (fderiv ℝ P) U := hc.fderiv_of_isOpen ho (by simp)
  exact pack_regular (A.contDiff.comp_contDiffOn hf)

theorem read_jac (P : Point m → Point a) :
    (chartAction.comp (readMatrix a m)) ∘ (flatten ∘ jacobian P) = fderiv ℝ P := by
  funext u
  change chartAction (unflat _ _ (flatten (jacobian P u))) = fderiv ℝ P u
  rw [unflat_flatten]
  change (toEuclideanLin (jacobian P u)).toContinuousLinearMap = _
  rw [jacobian, LinearEquiv.apply_symm_apply]
  rfl

/-- Lemma 2.46 (nri:s2:frame), eq:chart:finalbound. Any fixed linear
decoding multiplies the coordinate estimate by a fixed constant. -/
theorem read_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Point m → F} {z : Point m → Point n} {u : Point m} {δ C : ℝ}
    (T : Point n →L[ℝ] F) (he : T ∘ z = g) (hd : DifferentiableAt ℝ z u)
    (hp : 0 ≤ δ) (h : δ * ‖fderiv ℝ z u‖ ≤ C) :
    δ * ‖fderiv ℝ g u‖ ≤ ‖T‖ * C := by
  rw [← he, (T.hasFDerivAt.comp u hd.hasFDerivAt).fderiv]
  calc
    _ ≤ δ * (‖T‖ * ‖fderiv ℝ z u‖) :=
      mul_le_mul_of_nonneg_left (T.opNorm_comp_le _) hp
    _ = ‖T‖ * (δ * ‖fderiv ℝ z u‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (norm_nonneg _)

#print axioms pack_bounded
#print axioms jac_norm
#print axioms pack_regular
#print axioms pack_jac_regular
#print axioms read_jac
#print axioms read_bound
end FrameSmooth

end DefinableGradient.NormalChart
