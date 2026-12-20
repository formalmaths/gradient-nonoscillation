module

public import DefinableGradient.FrameBase
public import DefinableGradient.FrameTransverse
public import DefinableGradient.FrameFactors
public import DefinableGradient.FrameUniform

/-! # Choosing local graph and metric bounds in Lemma 2.46 -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.NormalChart

variable {𝓢 : OMinimal} {m : ℕ} {k : ℕ+} {L ε : ℝ} {β : ℚ}
    {𝔹 : Set (Point (m + k.val))} {M : Point (m + k.val) → Mat (m + k.val)}
    {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m} {h : Point m → Point k}
    {P : Point m → Point (m + k.val)} {𝓤 : Set (Point m)}
    {M₀ : Point m → Mat (m + k.val)} {E : Matrix (Fin (m + k.val)) (Fin k) ℝ}

/-- Lemma 2.46 (nri:s2:frame), the initial λ and ρ. Compare the quadratic
form to the Euclidean metric on the closed half-radius ball, and choose ρ
small enough that the graph remains in this ball. -/
theorem FrameData.local_bounds (f : FrameData 𝓢 m k L ε β 𝔹 M J 𝓓 b h P 𝓤 M₀ E) :
    ∃ K : ℝ, 1 ≤ K ∧ L ≤ K ∧ ∃ r : ℝ, 0 < r ∧ r < ε ∧
      Metric.ball (0 : Point m) r ⊆ 𝓤 ∧
      (∀ u v, ‖P u - P v‖ ≤ K * ‖u - v‖) ∧ (∀ u, ‖jacobian P u‖ ≤ K) ∧
      ∀ u ∈ Metric.ball (0 : Point m) r, (M₀ u)ᵀ = M₀ u ∧ ‖M₀ u‖ ≤ K ∧
        ∀ z, K⁻¹ * ‖z‖ ^ 2 ≤ ⟪z, toEuclideanLin (M₀ u) z⟫ := by
  have hM := f.continuous
  have hm := f.metric
  rw [f.ball] at hM hm
  have hs : Metric.closedBall (0 : Point (m + k.val)) (ε / 2) ⊆ Metric.ball 0 ε :=
    Metric.closedBall_subset_ball (half_lt_self f.radius)
  obtain ⟨c, hc, hl⟩ := BlockRanks.ReducedChart.half_ball_lower f.radius hM hm
  obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn (hM.mono hs)
  obtain ⟨B, hB⟩ := f.position_lip
  obtain ⟨δ, hδ, hP⟩ := Metric.continuousAt_iff.mp (hB.continuous.continuousAt (x := 0))
    (ε / 2) (half_pos f.radius)
  let r := min δ (ε / 2)
  have hr : 0 < r := lt_min hδ (half_pos f.radius)
  have hr' : r < ε := (min_le_right _ _).trans_lt (half_lt_self f.radius)
  have hmap : MapsTo P (Metric.ball 0 r) (Metric.closedBall 0 (ε / 2)) := by
    intro u hu
    have h := hP ((Metric.mem_ball.mp hu).trans_le (min_le_left _ _))
    rw [f.position_zero] at h
    exact Metric.mem_closedBall.mpr h.le
  have hsub : Metric.ball (0 : Point m) r ⊆ 𝓤 := by
    rw [f.base, f.ball]
    exact fun _ hu ↦ hs (hmap hu)
  let K := max (max 1 L) (max (B : ℝ) (max C c⁻¹))
  have h1 : 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hL : L ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hBK : (B : ℝ) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hCK : C ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hi : c⁻¹ ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hK := zero_lt_one.trans_le h1
  have hc' : K⁻¹ ≤ c := by
    rw [inv_le_iff_one_le_mul₀ hK, mul_comm]
    exact (inv_le_iff_one_le_mul₀ hc).mp hi
  have hLip : ∀ u v, ‖P u - P v‖ ≤ K * ‖u - v‖ := by
    intro u v
    have h := hB.dist_le_mul u v
    rw [dist_eq_norm, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right hBK (norm_nonneg _))
  refine ⟨K, h1, hL, r, hr, hr', hsub, hLip, ?_, ?_⟩
  · intro u
    rw [FrameSmooth.jac_norm]
    exact norm_fderiv_le_of_lip' ℝ hK.le (Eventually.of_forall (fun v ↦ hLip v u))
  · intro u hu
    rw [f.pullback u (hsub hu)]
    exact ⟨(hm _ (hs (hmap hu))).1.symm, (hC _ (hmap hu)).trans hCK,
      fun z ↦ (mul_le_mul_of_nonneg_right hc' (sq_nonneg _)).trans (hl _ (hmap hu) z)⟩

#print axioms FrameData.local_bounds

end DefinableGradient.NormalChart
