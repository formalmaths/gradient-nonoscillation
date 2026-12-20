module

public import DefinableGradient.FreezePoint

/-! # Moving the metric in the chart -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Freezing
open Matrix Barrier.NoReturn

variable (C : Normal) {u : Point C.m} {v : Point C.k} {A : ℝ}

/-- Lemma 3.11 (nri:freezing), common κ for the two base cases. -/
def kappa (A : ℝ) := 2 * C.L * A * factor C

/-- Lemma 3.11 (nri:freezing), the two metric bounds with the common factor. -/
theorem combined (hc : ContDiffOn ℝ 1 (C.M ∘ C.P) C.U)
    (h₀ : ∀ x ∈ C.U, C.m = 0 → C.P x = 0)
    (h : (u, v) ∈ C.T ∩ C.Φ ⁻¹' Metric.ball 0 C.ε) (hpos : 0 < ‖u‖ + ‖v‖)
    (ha : 2 ≤ A) (hn : ‖C.N u‖ ≤ A) (hd : ‖fderiv ℝ C.P u‖ ≤ A)
    (hs : 0 < C.m → 2 * A * ‖v‖ ≤ ‖u‖) :
    ‖C.M (C.Φ (u, v)) - C.M (C.P u)‖ ≤ kappa C A * weight C u v * ‖v‖ ∧
    ‖fderiv ℝ (C.M ∘ C.P) u‖ ≤ kappa C A * weight C u v := by
  have ht : 0 ≤ weight C u v := Real.rpow_nonneg (norm_nonneg _) _
  have hL := C.flow.hL
  have ha' : 0 < A := by linarith
  have hf := zero_lt_one.trans_le (factor_one C)
  unfold kappa
  rcases Nat.eq_zero_or_pos C.m with hm|hm
  · obtain ⟨h₁,h₂⟩ := point_base C h₀ hm h hpos ha hn
    rw [h₂,norm_zero]
    refine ⟨h₁.trans ?_,by positivity⟩
    gcongr
    linarith
  · obtain ⟨h₁,h₂⟩ := positive_base C hc h hpos ha hn hd (hs hm)
    have hh := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * C.L * A) (factor_one C)
    exact ⟨h₁.trans (by gcongr),h₂.trans (by gcongr)⟩

/-- Lemma 3.11 (nri:freezing, eq:disk:move-metric), transport the
change in metric by the two chart factors. -/
theorem move_metric (ha : 2 ≤ A) (hz : ‖pairJac C.Φ u v‖ ≤ 2 * A)
    (he : ‖C.M (C.Φ (u, v)) - C.M (C.P u)‖ ≤ kappa C A * weight C u v * ‖v‖) :
    let Z := pairJac C.Φ u v
    ‖Zᵀ * (C.M (C.Φ (u, v)) - C.M (C.P u)) * Z‖ ≤
      4 * A ^ 2 * kappa C A * weight C u v * ‖v‖ := by
  intro Z
  have ha' : 0 < A := by linarith
  have ht : ‖Zᵀ‖ ≤ 2 * A := by
    rw [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose]
    exact hz
  refine (l2_opNorm_mul _ _).trans ?_
  refine (mul_le_mul ((l2_opNorm_mul _ _).trans
    (mul_le_mul ht he (norm_nonneg _) (by positivity))) hz (norm_nonneg _)
      (mul_nonneg (by positivity) ((norm_nonneg _).trans he))).trans_eq ?_
  ring

#print axioms combined
#print axioms move_metric

end DefinableGradient.NormalChart.Freezing
