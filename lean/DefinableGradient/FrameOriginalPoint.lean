module

public import DefinableGradient.FrameOriginalCanonical
public import DefinableGradient.FrameOriginalControl
public import DefinableGradient.FrameLocal

/-! # All twelve conclusions on the point cell, with the same constant -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Time Formula Minimum OMinimal

open FrameCalc
/-- Lemma 2.46 (nri:s2:frame), all twelve conclusions on a zero-dimensional
base. The distance function is one and the normal frame is the positive
inverse square root of the metric composed with vertical insertion. -/
theorem frame_point_original :
  ∀ (𝓢 : OMinimal) (k : ℕ+) (L ε : ℝ) (β : ℚ) 𝔹 M J 𝓓 b h P 𝓤 M₀ E,
  FrameData 𝓢 0 k L ε β 𝔹 M J 𝓓 b h P 𝓤 M₀ E →
  ∀ j : ℕ+, 3 ≤ j.val →
  ∃ H : ℝ, 1 ≤ H ∧ ∃ U ⊆ 𝓤, IsOpen U ∧ 𝓢.DefSet U ∧
  ∃ δ : Point 0 → ℝ, 𝓢.DefScalar univ δ ∧ (∀ u, δ u ∈ Icc 0 1) ∧
  ∃ (NH : Point 0 → Matrix (Fin 0) (Fin k) ℝ) (NV : Point 0 → Mat k)
    (N : Point 0 → Matrix (Fin (0 + k.val)) (Fin k) ℝ),
    ContDiffOn ℝ j.val NH U ∧ ContDiffOn ℝ j.val NV U ∧
    ContDiffOn ℝ j.val N U ∧ 𝓢.DefMap U (flatten ∘ N) ∧ J ∩ b ⁻¹' U ∈ 𝓓 ∧
    (∀ u ∈ U, N u = (columns (NH u)ᵀ (NV u)ᵀ)ᵀ) ∧
    ContDiffOn ℝ (j.val + 1 : ℕ) P U ∧ ContDiffOn ℝ j.val (M ∘ P) U ∧
    (0 < (0 : ℕ) → 0 ∉ U) ∧ U = δ ⁻¹' Ioc 0 1 ∧ (∀ u, δ u = cappedDistance U u) ∧
    (∀ u ∈ U, (0 : ℕ) = 0 → P u = 0 ∧ δ u = 1 ∧ N u = CFC.sqrt (M₀ u)⁻¹ * E) ∧
    (∀ u ∈ U \ {0}, ‖fderiv ℝ (M ∘ P) u‖ ≤ H * ‖u‖ ^ ((β : ℝ) - 1)) ∧
    (∀ u ∈ U, (jacobian P u)ᵀ * M₀ u * N u = 0) ∧
    (∀ u ∈ U, (N u)ᵀ * M₀ u * N u = 1) ∧
    (∀ u ∈ U, (N u)ᵀ * M₀ u * E * (NV u - jacobian h u * NH u) = 1) ∧
    ∀ u ∈ U, ∀ (S : Mat (0 + k.val)) (g : Mat 0),
      S = columns (jacobian P u) (N u) → g = (jacobian P u)ᵀ * M₀ u * jacobian P u →
      S.det * g.det ≠ 0 ∧ ‖S‖ + ‖S⁻¹‖ + ‖g‖ + ‖g⁻¹‖ +
        δ u * (‖fderiv ℝ (fderiv ℝ P) u‖ + ‖fderiv ℝ N u‖) ≤ H := by
  intro 𝓢 k L ε β 𝔹 M J 𝓓 b h P 𝓤 M₀ E f j _
  obtain ⟨K,hK,_,r,hr,_,hsb,_,hA,hM⟩ := f.local_bounds
  have hp := f.position_zero
  have hs : (univ : Set (Point 0)) ⊆ 𝓤 := by
    intro u _
    rw [Subsingleton.elim u 0]
    exact hsb (Metric.mem_ball_self hr)
  have hg : (M₀ 0).PosDef := by
    rw [f.pullback 0 (hs (mem_univ _))]
    exact (f.metric _ (show P 0 ∈ 𝔹 from f.base.subset (hs (mem_univ _)))).2
  let A := jacobian P 0
  let R := projected A (M₀ 0) E
  let N := normalized R (M₀ 0)
  let NV : Mat k := fun i j ↦ N (i.natAdd 0) j
  have hN : N = CFC.sqrt (M₀ 0)⁻¹ * E := (point_normalization E f.vertical (M₀ 0) hg A).2
  have halg := frame_point_algebra E f.vertical (M₀ 0) hg A
  dsimp only at halg
  rw [← hN] at halg
  obtain ⟨hblock,hn,hv,_⟩ := halg
  let F := fun _ : Point 0 ↦ N
  have hP : P = fun _ ↦ P 0 := funext fun x ↦ congrArg P (Subsingleton.elim x 0)
  have hp1 : ContDiffOn ℝ 1 P univ := by
    rw [hP]
    exact contDiffOn_const
  obtain ⟨hd,_,hc⟩ := f.control_original hK isOpen_univ hs hp1 (mem_univ 0)
    (hA 0) (hM 0 (Metric.mem_ball_self hr)) N (Subsingleton.elim _ _) hn
  let d := 0 + k.val
  let H : ℝ := (4 + 8 * (d : ℝ) ^ 2) * K ^ 3
  have hH : 1 ≤ H :=
    one_le_mul_of_one_le_of_one_le (by nlinarith [sq_nonneg (d : ℝ)]) (one_le_pow₀ hK)
  refine ⟨H,hH, univ, hs, isOpen_univ,
    (𝓢.defSet_zero univ).mpr (Or.inr rfl), fun _ ↦ 1, RankAux.point_def _ _ _,
    fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ ↦ 0, fun _ ↦ NV, F,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, RankAux.point_def _ _ _, ?_,
    fun _ _ ↦ hblock, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using f.time.self_mem
  · rw [hP]
    exact contDiffOn_const
  · rw [hP]
    exact contDiffOn_const
  · exact fun h ↦ (lt_irrefl _ h).elim
  · ext
    simp
  · intro u
    simp [cappedDistance]
  · intro u _ _
    rw [Subsingleton.elim u 0]
    exact ⟨hp,rfl,hN⟩
  · intro u hu
    exact (hu.2 (Subsingleton.elim u 0)).elim
  · intro u _
    exact Subsingleton.elim _ _
  · intro u _
    rw [Subsingleton.elim u 0]
    exact hn
  · intro u _
    rw [Subsingleton.elim u 0, Matrix.mul_zero, sub_zero]
    exact hv
  · rintro u _ _ _ rfl rfl
    rw [Subsingleton.elim u 0]
    refine ⟨hd,FrameSmooth.final_estimate hK (Nat.le_add_right 0 k.val)
      (Nat.add_pos_right 0 k.pos) hc ?_⟩
    have h₂ : fderiv ℝ (fderiv ℝ P) 0 = 0 := by
      rw [hP]
      simp
    have h₁ : fderiv ℝ F 0 = 0 := fderiv_const_apply N
    simp [h₁,h₂]

#print axioms frame_point_original

end DefinableGradient.NormalChart
