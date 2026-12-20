module

public import DefinableGradient.FrameProjection
public import DefinableGradient.FrameRootSmooth
public import DefinableGradient.FrameFactors
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Regularity of the projected Gram matrix and normalized frame -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Time Formula Minimum OMinimal

open scoped ContDiff
namespace FrameCalc
variable {a b c m j : ℕ} {W : Set (Point m)}

theorem smooth_mul {A : Point m → Matrix (Fin a) (Fin b) ℝ}
    {B : Point m → Matrix (Fin b) (Fin c) ℝ}
    (ha : ContDiffOn ℝ j A W) (hb : ContDiffOn ℝ j B W) :
    ContDiffOn ℝ j (fun u ↦ A u * B u) W := by
  let T : Matrix (Fin a) (Fin b) ℝ →L[ℝ]
      Matrix (Fin b) (Fin c) ℝ →L[ℝ] Matrix (Fin a) (Fin c) ℝ :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (mulLinearMap ℝ)).toContinuousLinearMap
  exact (T.contDiff.comp_contDiffOn ha).clm_apply hb

theorem smooth_transpose {A : Point m → Matrix (Fin a) (Fin b) ℝ}
    (ha : ContDiffOn ℝ j A W) :
    ContDiffOn ℝ j (fun u ↦ (A u)ᵀ) W :=
  (transposeLinearEquiv (Fin a) (Fin b) ℝ ℝ).toContinuousLinearEquiv.contDiff.comp_contDiffOn ha

/-- Lemma 2.46 (nri:s2:frame), regularity in eq:chart:project. -/
theorem smooth_projected {D : Point m → Matrix (Fin a) (Fin m) ℝ}
    {Z : Point m → Mat a} (V : Matrix (Fin a) (Fin b) ℝ)
    (hi : ContDiffOn ℝ ∞ (fun A : Mat m ↦ A⁻¹) {A | A.PosDef})
    (hD : ContDiffOn ℝ j D W) (hZ : ContDiffOn ℝ j Z W)
    (hpos : ∀ u ∈ W, ((D u)ᵀ * Z u * D u).PosDef) :
    ContDiffOn ℝ j (fun u ↦ projected (D u) (Z u) V) W := by
  have hDZ := smooth_mul (smooth_transpose hD) hZ
  have hg := smooth_mul hDZ hD
  have hgi := (contDiffOn_infty.mp hi j).comp hg (fun u hu ↦ hpos u hu)
  have hV : ContDiffOn ℝ j (fun _ : Point m ↦ V) W := contDiffOn_const
  exact hV.sub (smooth_mul hD (smooth_mul hgi (smooth_mul hDZ hV)))

/-- Lemma 2.46 (nri:s2:frame), regularity in eq:chart:block. -/
theorem smooth_normalized {R : Point m → Matrix (Fin a) (Fin b) ℝ}
    {Z : Point m → Mat a}
    (hi : ContDiffOn ℝ ∞ (fun A : Mat b ↦ CFC.sqrt A⁻¹) {A | A.PosDef})
    (hR : ContDiffOn ℝ j R W) (hZ : ContDiffOn ℝ j Z W)
    (hpos : ∀ u ∈ W, ((R u)ᵀ * Z u * R u).PosDef) :
    ContDiffOn ℝ j (fun u ↦ normalized (R u) (Z u)) W := by
  have hg := smooth_mul (smooth_mul (smooth_transpose hR) hZ) hR
  exact smooth_mul hR ((contDiffOn_infty.mp hi j).comp hg (fun u hu ↦ hpos u hu))

#print axioms smooth_mul
#print axioms smooth_transpose
#print axioms smooth_projected
#print axioms smooth_normalized
end FrameCalc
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
theorem FrameData.regular_frame (hm : 0 < m) {W : Set (Point m)} (hs : W ⊆ 𝓤)
    (ho : IsOpen W) (hd : 𝓢.DefSet W) (j : ℕ)
    (hp : ContDiffOn ℝ (j + 1 : ℕ) P W) (hmc : ContDiffOn ℝ j (M ∘ P) W)
    (hP : 𝓢.DefMap W P) (hM : 𝓢.DefMap W (flatten ∘ M₀)) :
    ∃ N : Point m → Matrix (Fin (m + k.val)) (Fin k) ℝ, 𝓢.DefMap W (flatten ∘ N) ∧
      ContDiffOn ℝ j N W ∧
      ∀ u ∈ W, (jacobian P u)ᵀ * M₀ u * N u = 0 ∧ (N u)ᵀ * M₀ u * N u = 1 := by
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
  have hdet (u) (hu : u ∈ W) := (hg u hu).det_pos.ne'
  have hgram (u) (hu : u ∈ W) : ((R u)ᵀ * M₀ u * R u).PosDef :=
    projected_gram (D u) (M₀ u) E (hpos u hu) (f.graph_direct ho hp1 hh u hu).2
  have hd' := Nat.add_pos_right m k.pos
  have hD : MDef 𝓢 W D := RankAux.jacobian_def hd' ho hP hp1
  have hR : MDef 𝓢 W R := projected_def E hm hd' k.pos hd hD hM hdet
  have hZ : ContDiffOn ℝ j M₀ W := hmc.congr fun u hu ↦ f.pullback u (hs hu)
  have hDc : ContDiffOn ℝ j D W := by
    let A : (Point m →L[ℝ] Point (m + k.val)) →L[ℝ] Matrix (Fin (m + k.val)) (Fin m) ℝ :=
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).symm.toLinearMap
        |>.toContinuousLinearMap
    exact A.contDiff.comp_contDiffOn (hp.fderiv_of_isOpen ho (by simp))
  have hRc : ContDiffOn ℝ j R W :=
    smooth_projected E (inverse_matrix_smooth m) hDc hZ hg
  exact ⟨N, normalized_def hm hd' k.pos hR hM hgram,
    smooth_normalized (inverse_sqrt_smooth k.val) hRc hZ hgram,
    fun u hu ↦ normalized_identities
      (projected_orthogonal (D u) (M₀ u) E (hdet u hu)) (hgram u hu)⟩

#print axioms FrameData.regular_frame

end DefinableGradient.NormalChart
