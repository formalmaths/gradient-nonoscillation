module

public import DefinableGradient.FrameOriginalSpectral
public import DefinableGradient.FrameRestriction

/-! # Estimate the four norms together and retain the frame bound -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Time Formula Minimum OMinimal

variable {𝓢 : OMinimal} {m : ℕ} {k : ℕ+} {L ε : ℝ} {β : ℚ}
    {𝔹 : Set (Point (m + k.val))} {M : Point (m + k.val) → Mat (m + k.val)}
    {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m} {h : Point m → Point k}
    {P : Point m → Point (m + k.val)} {𝓤 : Set (Point m)}
    {M₀ : Point m → Mat (m + k.val)} {E : Matrix (Fin (m + k.val)) (Fin k) ℝ}
    (f : FrameData 𝓢 m k L ε β 𝔹 M J 𝓓 b h P 𝓤 M₀ E)

include f

/-- Lemma 2.46 (nri:s2:frame), uniform estimates after eq:chart:block. -/
theorem FrameData.control_original {K : ℝ} (hK : 1 ≤ K) {W : Set (Point m)}
    (ho : IsOpen W) (hw : W ⊆ 𝓤) (hp : ContDiffOn ℝ 1 P W)
    {u : Point m} (hu : u ∈ W) (hD : ‖jacobian P u‖ ≤ K)
    (hM : (M₀ u)ᵀ = M₀ u ∧ ‖M₀ u‖ ≤ K ∧
      ∀ z, K⁻¹ * ‖z‖ ^ 2 ≤ ⟪z, toEuclideanLin (M₀ u) z⟫)
    (N : Matrix (Fin (m + k.val)) (Fin k) ℝ)
    (hor : (jacobian P u)ᵀ * M₀ u * N = 0) (hn : Nᵀ * M₀ u * N = 1) :
    let S := columns (jacobian P u) N
    let g := (jacobian P u)ᵀ * M₀ u * jacobian P u
    S.det * g.det ≠ 0 ∧ ‖S‖ ≤ K ^ 3 ∧ ‖S‖ + ‖S⁻¹‖ + ‖g‖ + ‖g⁻¹‖ ≤ 4 * K ^ 3 := by
  have hl (v : Point m) : ‖v‖ ≤ ‖toEuclideanLin (jacobian P u) v‖ := by
    rw [f.tangent ho hp (RankAux.regular_h f.graph hp) u hu v]
    exact Fourth.norm_first _ _
  have hpos : (M₀ u).PosDef := by
    rw [f.pullback u (hw hu)]
    exact (f.metric _ (show P u ∈ 𝔹 from f.base.subset (hw hu))).2
  have hg := FrameCalc.gram_pos (jacobian P u) (M₀ u) hpos
    (f.graph_direct ho hp (RankAux.regular_h f.graph hp) u hu).1
  obtain ⟨hd,h₁,h₂,h₃,h₄⟩ :=
    frame_estimates_original _ _ _ hK hD hl hM.1 hM.2.1 hM.2.2 hg hor hn
  exact ⟨hd,h₁,by linarith⟩

#print axioms FrameData.control_original

end DefinableGradient.NormalChart
