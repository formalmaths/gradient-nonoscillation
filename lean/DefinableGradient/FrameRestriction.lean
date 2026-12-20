module

public import DefinableGradient.FrameControl
public import DefinableGradient.FrameRead
public import DefinableGradient.FrameTransverse
public import DefinableGradient.FrameUniform
import Mathlib.Tactic.Linarith

/-! # Selecting the final open restriction and keeping the scaled estimates -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Time Formula Minimum OMinimal

open FrameSmooth

/-- Lemma 2.46 (nri:s2:frame), eq:chart:sign through eq:chart:partial.
Apply the sign and half-segment argument to the two finite coordinate
families whose disjoint union consists of the entries of S. -/
theorem weighted_blocks {𝓢 : OMinimal} {m : ℕ} {k : ℕ+} {d : ℕ} {j : ℕ+}
    {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m} {W : Set (Point m)}
    {P : Point m → Point d} {N : Point m → Matrix (Fin d) (Fin k) ℝ} {K : ℝ}
    (hm : 0 < m) (hd : d = m + k.val) (hj : 3 ≤ j.val) (hK : 1 ≤ K)
    (ht : IsTimeFilter J 𝓓) (hb : CompleteOpenType 𝓢 J 𝓓 J b)
    (ho : IsOpen W) (hw : 𝓢.DefSet W) (hl : J ∩ b ⁻¹' W ∈ 𝓓)
    (hP : 𝓢.DefMap W P) (hN : 𝓢.DefMap W (flatten ∘ N))
    (hp : ContDiffOn ℝ (j.val + 1 : ℕ) P W) (hn : ContDiffOn ℝ j.val N W)
    (hA : ∀ u ∈ W, ‖jacobian P u‖ ≤ K) (hB : ∀ u ∈ W, ‖N u‖ ≤ K ^ 2) :
    ∃ U ⊆ W, IsOpen U ∧ 𝓢.DefSet U ∧ J ∩ b ⁻¹' U ∈ 𝓓 ∧
      ∀ u ∈ U, cappedDistance U u * (‖fderiv ℝ (fderiv ℝ P) u‖ + ‖fderiv ℝ N u‖) ≤
        4 * d * Real.sqrt m * K ^ 3 + 4 * d * Real.sqrt m * K ^ 3 := by
  have hd' : 0 < d := by omega
  have h₁ : (2 : WithTop ℕ∞) ≤ (j.val : WithTop ℕ∞) := by
    exact_mod_cast (show 2 ≤ j.val by omega)
  have hpc : ContDiffOn ℝ 1 P W := hp.of_le (by exact_mod_cast Nat.succ_pos _)
  have hA' := RankAux.jacobian_def hd' ho hP hpc
  have hBp : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK (by decide)
  have hAp : K ≤ K ^ 3 := by simpa using pow_le_pow_right₀ hK (show 1 ≤ 3 by decide)
  obtain ⟨U,hU,hu,hdu,hlu,h₁'⟩ := read_precise hm (Nat.mul_pos hd' hm)
    (Nat.mul_le_mul_left d (show m ≤ d by omega)) ht hb hl ho hw hA'
    ((pack_jac_regular ho hp).of_le h₁) (show 0 ≤ K ^ 3 by positivity)
    (fun u hu i ↦ (entry_norm _ i).trans ((hA u hu).trans hAp))
    _ (action_read_norm d m) (read_jac P)
  obtain ⟨V,hV,hv,hdv,hlv,h₂'⟩ := read_precise hm (Nat.mul_pos hd' k.pos)
    (Nat.mul_le_mul_left d (show k.val ≤ d by omega)) ht hb hl ho hw hN
    ((pack_regular hn).of_le h₁) (show 0 ≤ K ^ 3 by positivity)
    (fun u hu i ↦ (entry_norm _ i).trans ((hB u hu).trans hBp))
    _ (read_norm d k.val) (unpack_matrix N)
  have hdUV : 𝓢.DefSet (U ∩ V) :=
    (show Test 𝓢 (fun u ↦ u ∈ U) from hdu).conj (show Test 𝓢 (fun u ↦ u ∈ V) from hdv)
  refine ⟨U ∩ V, inter_subset_left.trans hU, hu.inter hv, hdUV, ?_⟩
  exact together ht hlu hlv (p := fun u ↦ ‖fderiv ℝ (fderiv ℝ P) u‖)
    (q := fun u ↦ ‖fderiv ℝ N u‖) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) h₁' h₂'

#print axioms weighted_blocks

variable {𝓢 : OMinimal} {m : ℕ} {k : ℕ+} {L ε : ℝ} {β : ℚ}
    {𝔹 : Set (Point (m + k.val))} {M : Point (m + k.val) → Mat (m + k.val)}
    {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m} {h : Point m → Point k}
    {P : Point m → Point (m + k.val)} {𝓤 : Set (Point m)}
    {M₀ : Point m → Mat (m + k.val)} {E : Matrix (Fin (m + k.val)) (Fin k) ℝ}
    (f : FrameData 𝓢 m k L ε β 𝔹 M J 𝓓 b h P 𝓤 M₀ E)

include f

/-- Lemma 2.46 (nri:s2:frame), uniform estimates after eq:chart:block. -/
theorem FrameData.control {K : ℝ} (hK : 1 ≤ K) {W : Set (Point m)}
    (ho : IsOpen W) (hp : ContDiffOn ℝ 1 P W)
    {u : Point m} (hu : u ∈ W) (hD : ‖jacobian P u‖ ≤ K)
    (hM : (M₀ u)ᵀ = M₀ u ∧ ‖M₀ u‖ ≤ K ∧
      ∀ z, K⁻¹ * ‖z‖ ^ 2 ≤ ⟪z, toEuclideanLin (M₀ u) z⟫)
    (N : Matrix (Fin (m + k.val)) (Fin k) ℝ)
    (hor : (jacobian P u)ᵀ * M₀ u * N = 0) (hn : Nᵀ * M₀ u * N = 1) :
    let S := columns (jacobian P u) N
    let g := (jacobian P u)ᵀ * M₀ u * jacobian P u
    S.det * g.det ≠ 0 ∧ ‖S‖ + ‖S⁻¹‖ + ‖g‖ + ‖g⁻¹‖ ≤ 4 * K ^ 3 ∧ ‖N‖ ≤ K ^ 2 := by
  have hl (v : Point m) : ‖v‖ ≤ ‖toEuclideanLin (jacobian P u) v‖ := by
    rw [f.tangent ho hp (RankAux.regular_h f.graph hp) u hu v]
    exact Fourth.norm_first _ _
  obtain ⟨hd,h₁,h₂,h₃,h₄,h₅⟩ :=
    frame_estimates _ _ _ hK hD hl hM.1 hM.2.1 hM.2.2 hor hn
  have h₂₃ : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK (by decide)
  have h₁₃ : K ≤ K ^ 3 := by simpa using pow_le_pow_right₀ hK (show 1 ≤ 3 by decide)
  exact ⟨hd,by linarith,h₅⟩

#print axioms FrameData.control

end DefinableGradient.NormalChart
