module

public import DefinableGradient.FrameOriginalRoot
public import DefinableGradient.FrameOriginalBlock
public import DefinableGradient.FrameTransverse
public import DefinableGradient.FrameRegular
public import DefinableGradient.FrameOriginalCramer

/-! # The projected frame on the smooth cell -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Time Formula Minimum OMinimal

open scoped ContDiff
open FrameCalc
variable {𝓢 : OMinimal} {m : ℕ} {k : ℕ+} {L ε : ℝ} {β : ℚ}
    {𝔹 : Set (Point (m + k.val))} {M : Point (m + k.val) → Mat (m + k.val)}
    {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m} {h : Point m → Point k}
    {P : Point m → Point (m + k.val)} {𝓤 : Set (Point m)}
    {M₀ : Point m → Mat (m + k.val)} {E : Matrix (Fin (m + k.val)) (Fin k) ℝ}
    (f : FrameData 𝓢 m k L ε β 𝔹 M J 𝓓 b h P 𝓤 M₀ E)

include f

/-- Lemma 2.46 (nri:s2:frame). Apply the two positive-cone calculus results
to the pullback and the projected normal Gram matrix respectively. -/
theorem FrameData.regular_frame_original (hm : 0 < m) {W : Set (Point m)} (hs : W ⊆ 𝓤)
    (ho : IsOpen W) (hd : 𝓢.DefSet W) (j : ℕ)
    (hp : ContDiffOn ℝ (j + 1 : ℕ) P W) (hmc : ContDiffOn ℝ j (M ∘ P) W)
    (hP : 𝓢.DefMap W P) (hM : 𝓢.DefMap W (flatten ∘ M₀))
    {K : ℝ} (hK : 0 < K)
    (hl : ∀ u ∈ W, ∀ z, K⁻¹ * ‖z‖ ^ 2 ≤ ⟪z, toEuclideanLin (M₀ u) z⟫)
    (hsym : ∀ u ∈ W, (M₀ u)ᵀ = M₀ u) :
    ∃ N : Point m → Matrix (Fin (m + k.val)) (Fin k) ℝ, 𝓢.DefMap W (flatten ∘ N) ∧
      ContDiffOn ℝ j N W ∧
      ∀ u ∈ W, let S := columns (jacobian P u) (N u)
                let g := (jacobian P u)ᵀ * M₀ u * jacobian P u
                Sᵀ * M₀ u * S = fun i j ↦ Matrix.fromBlocks g 0 0 (1 : Mat k)
                  (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by
  let D := jacobian P
  let R := fun u ↦ projected (D u) (M₀ u) E
  let N := fun u ↦ normalized (R u) (M₀ u)
  have hp1 : ContDiffOn ℝ 1 P W := hp.of_le (by exact_mod_cast Nat.succ_pos j)
  have hh := RankAux.regular_h f.graph hp1
  have hpos (u) (hu : u ∈ W) : (M₀ u).PosDef := by
    rw [f.pullback u (hs hu)]
    exact (f.metric _ (show P u ∈ 𝔹 from f.base.subset (hs hu))).2
  have hg (u) (hu : u ∈ W) : ((D u)ᵀ * M₀ u * D u).PosDef :=
    gram_pos _ _ (hpos u hu) (f.graph_direct ho hp1 hh u hu).1
  have hdet (u) (hu : u ∈ W) : ((D u)ᵀ * M₀ u * D u).det ≠ 0 := by
    have hlen (v : Point m) : ‖v‖ ≤ ‖toEuclideanLin (D u) v‖ := by
      rw [show D = jacobian P from rfl, f.tangent ho hp1 hh u hu v]
      exact Fourth.norm_first _ _
    exact (frame_coercive_inverse _ hK
      (frame_pullback_lower (inv_pos.mpr hK) hlen (hl u hu))).1
  have hgram (u) (hu : u ∈ W) : ((R u)ᵀ * M₀ u * R u).PosDef :=
    projected_gram (D u) (M₀ u) E (hpos u hu) (f.graph_direct ho hp1 hh u hu).2
  have hd' := Nat.add_pos_right m k.pos
  have hD : MDef 𝓢 W D := RankAux.jacobian_def hd' ho hP hp1
  have hR : MDef 𝓢 W R := projected_def_original E hm hd' k.pos hd hD hM hdet
  have hZ : ContDiffOn ℝ j M₀ W := hmc.congr fun u hu ↦ f.pullback u (hs hu)
  have hDc : ContDiffOn ℝ j D W := by
    let A : (Point m →L[ℝ] Point (m + k.val)) →L[ℝ] Matrix (Fin (m + k.val)) (Fin m) ℝ :=
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).symm.toLinearMap
        |>.toContinuousLinearMap
    exact A.contDiff.comp_contDiffOn (hp.fderiv_of_isOpen ho (by simp))
  have hRc : ContDiffOn ℝ j R W :=
    smooth_projected E (inverse_matrix_smooth m) hDc hZ hg
  exact ⟨N, normalized_def_original hm hd' k.pos hR hM hgram,
    smooth_normalized (inverse_sqrt_original k.val) hRc hZ hgram,
    fun u hu ↦ (frame_block_original _ _ _ (hsym u hu)).mpr (normalized_identities
      (projected_orthogonal (D u) (M₀ u) E (hdet u hu)) (hgram u hu))⟩

#print axioms FrameData.regular_frame_original

end DefinableGradient.NormalChart
