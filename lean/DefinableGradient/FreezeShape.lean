module

public import DefinableGradient.FreezePair
public import DefinableGradient.FreezeDual

/-! # Euclidean duality for the error in the metric -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Freezing
open Matrix Barrier.NoReturn

variable (C : Normal) {u : Point C.m} {v : Point C.k} {A K : ℝ}

/-- Lemma 3.11 (nri:freezing, eq:disk:pair), estimate the second summand
in the pairing identity by using the tangent and normal estimates. -/
theorem second_term (hc : ContDiffOn ℝ 1 (C.M ∘ C.P) C.U) (hu : u ∈ C.U)
    (hd : ‖fderiv ℝ C.P u‖ ≤ A) (hn : ‖C.N u‖ ≤ A) (hm : ‖C.M (C.P u)‖ ≤ A)
    (hk : ‖fderiv ℝ (C.M ∘ C.P) u‖ ≤ K) (f : Point C.m) (hf : ‖f‖ ≤ 1)
    (π₀ : Mat C.k) (hp : v ≠ 0 → π₀ = 1 - ‖v‖ ^ (-2 : ℝ) • vecMulVec v.ofLp v.ofLp)
    (b : Point C.m) (q : Point C.k) :
    |⟪toEuclideanLin (frozen C u) (concatenate b q),
      chartAction (C.M (C.P u)) (chartAction (fderiv ℝ C.N u f) v)⟫| ≤
    A ^ 2 * ‖v‖ * (‖fderiv ℝ C.N u b‖ + 2 * K * ‖b‖) +
    A ^ 2 * ‖v‖ * (K * ‖q‖ + ‖fderiv ℝ C.N u‖ * ‖toEuclideanLin π₀ q‖) := by
  rw [frozen,columns_action,jacobian,LinearEquiv.apply_symm_apply,inner_add_left]
  exact (abs_add_le _ _).trans (add_le_add (tangent_bound C hc hu hd hn hm hk hf b v)
    (perp C hc hu hn hm hk hf π₀ hp q))

/-- Lemma 3.11 (nri:freezing, nri:fi:shape), triangle inequality for the
difference of the moved and frozen pullbacks applied to a test direction. -/
theorem split_error {d p : ℕ} (Z : Matrix (Fin d) (Fin p) ℝ) (M R : Mat d) (D : Mat p)
    (x y : Point p) :
    |⟪x, toEuclideanLin (Zᵀ * M * Z - D) y⟫| ≤
    |⟪x, chartAction (Zᵀ * (M - R) * Z) y⟫| + |⟪x, toEuclideanLin (Zᵀ * R * Z - D) y⟫| := by
  have he : Zᵀ * M * Z - D = Zᵀ * (M - R) * Z + (Zᵀ * R * Z - D) := by
    rw [Matrix.mul_sub,Matrix.sub_mul,sub_add_sub_cancel]
  rw [he,map_add,LinearMap.add_apply,inner_add_right]
  exact abs_add_le _ _

/-- Lemma 3.11 (nri:freezing, nri:fi:shape), the dual estimate for every
H above the stated threshold. -/
theorem shape {H : ℝ} (hc : ContDiffOn ℝ 1 (C.M ∘ C.P) C.U)
    (h : (u, v) ∈ C.T) (ha : 2 ≤ A) (hh : 10 * A ^ 2 * (1 + kappa C A) ≤ H)
    (hd : ‖fderiv ℝ C.P u‖ ≤ A) (hn : ‖C.N u‖ ≤ A) (hm : ‖C.M (C.P u)‖ ≤ A)
    (hk : ‖fderiv ℝ (C.M ∘ C.P) u‖ ≤ kappa C A * weight C u v)
    (hz : ‖pairJac C.Φ u v‖ ≤ 2 * A)
    (he : ‖C.M (C.Φ (u, v)) - C.M (C.P u)‖ ≤ kappa C A * weight C u v * ‖v‖)
    (π₀ : Mat C.k) (hp : v ≠ 0 → π₀ = 1 - ‖v‖ ^ (-2 : ℝ) • vecMulVec v.ofLp v.ofLp)
    (b : Point C.m) (q : Point C.k) :
    let Z := pairJac C.Φ u v
    ‖toEuclideanLin (Zᵀ * C.M (C.Φ (u, v)) * Z - diskDiag (C.g u) (1 : Mat C.k))
      (concatenate b q)‖ ≤ H * ‖v‖ * (‖fderiv ℝ C.N u b‖ + weight C u v * (‖b‖ + ‖q‖) +
        ‖fderiv ℝ C.N u‖ * ‖toEuclideanLin π₀ q‖) := by
  intro Z
  have hu : u ∈ C.U := (C.tube.1 h).1
  have hL := C.flow.hL
  have hf := zero_lt_one.trans_le (factor_one C)
  have ha' : 0 < A := by linarith
  have hκ : 0 ≤ kappa C A := by unfold kappa; positivity
  have ht : 0 ≤ weight C u v := Real.rpow_nonneg (norm_nonneg _) _
  have hH : 0 ≤ H := le_trans (by positivity) hh
  apply dual (m := C.m) (k := C.k.val) _ (by positivity)
  intro f l hfl
  have h₁ := (Fourth.norm_first f l).trans_eq hfl
  have h₂ : ‖concatenate b q‖ ≤ ‖b‖ + ‖q‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),Fourth.norm_cat,add_sq]
    linarith only [show 0 ≤ 2 * ‖b‖ * ‖q‖ by positivity]
  have h₃ : ‖toEuclideanLin Z (concatenate f l)‖ ≤ 2 * A := by
    exact (action hz (concatenate f l)).trans_eq (by rw [hfl,mul_one])
  have hmove := pairing hfl.le (move_metric C ha hz he) h₂
  have hp₁ := pairing h₃ hm (chart_action_bound (fderiv ℝ C.N u b) v)
  have hp₂ := second_term C hc hu hd hn hm hk f h₁ π₀ hp b q
  refine (split_error Z _ (C.M (C.P u)) _ _ _).trans ?_
  rw [pair C h f b l q]
  exact (add_le_add hmove ((abs_add_le _ _).trans (add_le_add hp₁ hp₂))).trans
    (collect_terms hh hκ ht (norm_nonneg v) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

#print axioms second_term
#print axioms split_error
#print axioms shape

end DefinableGradient.NormalChart.Freezing
