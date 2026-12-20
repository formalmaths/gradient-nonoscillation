module

public import DefinableGradient.FreezeProjection

/-! # Estimate of the normal pairing by radial splitting -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Freezing
open Matrix Barrier.NoReturn

variable (C : Normal) {u : Point C.m} {v : Point C.k} {A K : ℝ} {f : Point C.m}

/-- Lemma 3.11 (nri:freezing), bound a matrix applied to a vector. -/
theorem action {d k : ℕ} {M : Matrix (Fin d) (Fin k) ℝ} {B : ℝ}
    (hm : ‖M‖ ≤ B) (y : Point k) : ‖chartAction M y‖ ≤ B * ‖y‖ :=
  (chart_action_bound _ _).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

/-- Lemma 3.11 (nri:freezing, eq:disk:perp), control the radial term using
the differentiated normal energy. -/
theorem radial_estimate (hc : ContDiffOn ℝ 1 (C.M ∘ C.P) C.U) (hu : u ∈ C.U)
    (hn : ‖C.N u‖ ≤ A) (hk : ‖fderiv ℝ (C.M ∘ C.P) u‖ ≤ K) (hf : ‖f‖ ≤ 1) (v : Point C.k) :
    |⟪chartAction (C.N u) v, chartAction (C.M (C.P u)) (chartAction (fderiv ℝ C.N u f) v)⟫| ≤
      A ^ 2 * K * ‖v‖ ^ 2 := by
  have hb := pairing (action hn v) (unit_apply hk hf) (action hn v)
  rw [← abs_neg,← radial C hc hu f v,abs_mul,abs_of_pos two_pos] at hb
  apply le_trans _ (le_of_eq (by ring : A * ‖v‖ * (K * (A * ‖v‖)) = A ^ 2 * K * ‖v‖ ^ 2))
  linarith only [hb,abs_nonneg
    ⟪chartAction (C.N u) v, chartAction (C.M (C.P u)) (chartAction (fderiv ℝ C.N u f) v)⟫]

/-- Lemma 3.11 (nri:freezing, eq:disk:perp), combine the perpendicular and
radial estimates, retaining the differentiated metric factor K = κτ. -/
theorem perp (hc : ContDiffOn ℝ 1 (C.M ∘ C.P) C.U) (hu : u ∈ C.U)
    (hn : ‖C.N u‖ ≤ A) (hm : ‖C.M (C.P u)‖ ≤ A) (hk : ‖fderiv ℝ (C.M ∘ C.P) u‖ ≤ K)
    (hf : ‖f‖ ≤ 1) (π₀ : Mat C.k)
    (hp : v ≠ 0 → π₀ = 1 - ‖v‖ ^ (-2 : ℝ) • vecMulVec v.ofLp v.ofLp) (q : Point C.k) :
    |⟪chartAction (C.N u) q, chartAction (C.M (C.P u)) (chartAction (fderiv ℝ C.N u f) v)⟫| ≤
    A ^ 2 * ‖v‖ * (K * ‖q‖ + ‖fderiv ℝ C.N u‖ * ‖toEuclideanLin π₀ q‖) := by
  by_cases hv : v = 0
  · simp [hv]
  have hK := (norm_nonneg _).trans hk
  obtain ⟨c,he,hc'⟩ := split v q hv π₀ (hp hv)
  have he' := congrArg (chartAction (C.N u)) he
  rw [map_add,map_smul] at he'
  rw [he',inner_add_left,real_inner_smul_left]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hy := action (unit_apply (le_refl ‖fderiv ℝ C.N u‖) hf) v
  have h₁ := pairing (action hn (toEuclideanLin π₀ q)) hm hy
  have h₂ := mul_le_mul_of_nonneg_left (radial_estimate C hc hu hn hk hf v) (abs_nonneg c)
  refine (add_le_add h₁ h₂).trans ?_
  calc
    _ = A ^ 2 * ‖v‖ * (‖fderiv ℝ C.N u‖ * ‖toEuclideanLin π₀ q‖) +
        A ^ 2 * K * (|c| * ‖v‖ ^ 2) := by ring
    _ ≤ A ^ 2 * ‖v‖ * (‖fderiv ℝ C.N u‖ * ‖toEuclideanLin π₀ q‖) +
        A ^ 2 * K * (‖v‖ * ‖q‖) := by gcongr
    _ = _ := by ring

#print axioms action
#print axioms radial_estimate
#print axioms perp

end DefinableGradient.NormalChart.Freezing
