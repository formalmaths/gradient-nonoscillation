module

public import DefinableGradient.FrameWeighted
public import DefinableGradient.FrameFactors
import Mathlib.Tactic.Linarith

/-! # Reading the two blocks of the weighted frame derivative -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Time Formula Minimum OMinimal

namespace FrameSmooth
variable {𝓢 : OMinimal} {m n d : ℕ} {J : Set ℝ} {𝓓 : Set (Set ℝ)}
    {b : ℝ → Point m} {W U : Set (Point m)} {C : ℝ}

/-- Lemma 2.46 (nri:s2:frame), eq:chart:partial to eq:chart:finalbound.
There are at most d² entries in either block of S. -/
theorem read_precise {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Point m → F} {z : Point m → Point n}
    (hm : 0 < m) (hn : 0 < n) (hd : n ≤ d * d)
    (ht : IsTimeFilter J 𝓓) (hb : CompleteOpenType 𝓢 J 𝓓 J b)
    (hW : J ∩ b ⁻¹' W ∈ 𝓓) (ho : IsOpen W) (hw : 𝓢.DefSet W)
    (hz : 𝓢.DefMap W z) (hr : ContDiffOn ℝ 2 z W)
    (hc : 0 ≤ C) (hbound : ∀ u ∈ W, ∀ i, |z u i| ≤ C)
    (T : Point n →L[ℝ] F) (hT : ‖T‖ ≤ 1) (he : T ∘ z = g) :
    ∃ U ⊆ W, IsOpen U ∧ 𝓢.DefSet U ∧ J ∩ b ⁻¹' U ∈ 𝓓 ∧
      ∀ u ∈ U, cappedDistance U u * ‖fderiv ℝ g u‖ ≤ 4 * d * Real.sqrt m * C := by
  obtain ⟨U,hs,hu,hdU,hl,hest⟩ := FrameWeighted.precise hm hn ht hb hW ho hw hz hr hc hbound
  refine ⟨U,hs,hu,hdU,hl,fun u h ↦ ?_⟩
  have hdiff := (hr.differentiableOn (by simp)).differentiableAt (ho.mem_nhds (hs h))
  have hd' : Real.sqrt n ≤ (d : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by rw [sq]; exact_mod_cast hd⟩
  refine (read_bound T he hdiff (cap_range U u).1 (hest u h)).trans ?_
  calc
    _ ≤ 1 * (Real.sqrt m * (d * (4 * C))) :=
      mul_le_mul hT (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hd' (by positivity)) (by positivity))
        (by positivity) zero_le_one
    _ = _ := by ring

/-- Lemma 2.46 (nri:s2:frame), the common sign restriction is the
intersection of the restrictions for DP and N. -/
theorem together {V : Set (Point m)} (ht : IsTimeFilter J 𝓓)
    (hu : J ∩ b ⁻¹' U ∈ 𝓓) (hv : J ∩ b ⁻¹' V ∈ 𝓓)
    {p q : Point m → ℝ} (hp : ∀ u, 0 ≤ p u) (hq : ∀ u, 0 ≤ q u)
    (h₁ : ∀ u ∈ U, cappedDistance U u * p u ≤ C)
    (h₂ : ∀ u ∈ V, cappedDistance V u * q u ≤ C) :
    J ∩ b ⁻¹' (U ∩ V) ∈ 𝓓 ∧
      ∀ u ∈ U ∩ V, cappedDistance (U ∩ V) u * (p u + q u) ≤ C + C := by
  refine ⟨ht.upward (ht.inter hu hv) (fun _ h ↦ ⟨h.1.1,h.1.2,h.2.2⟩)
    inter_subset_left,fun u h ↦ ?_⟩
  rw [mul_add]
  exact add_le_add
    ((mul_le_mul_of_nonneg_right (cap_mono inter_subset_left u) (hp u)).trans (h₁ u h.1))
    ((mul_le_mul_of_nonneg_right (cap_mono inter_subset_right u) (hq u)).trans (h₂ u h.2))

/-- Lemma 2.46 (nri:s2:frame), the manuscript's final scalar estimate. -/
theorem final_estimate {K X Y : ℝ} (hK : 1 ≤ K) (hm : m ≤ d) (hd : 1 ≤ d)
    (hx : X ≤ 4 * K ^ 3)
    (hy : Y ≤ 4 * d * Real.sqrt m * K ^ 3 + 4 * d * Real.sqrt m * K ^ 3) :
    X + Y ≤ (4 + 8 * (d : ℝ) ^ 2) * K ^ 3 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : Real.sqrt m ≤ (d : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, (show (m : ℝ) ≤ d by exact_mod_cast hm).trans
      (by nlinarith)⟩
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 4 * (d : ℝ) by positivity)) (show 0 ≤ K ^ 3 by positivity)
  linarith

#print axioms read_precise
#print axioms together
#print axioms final_estimate
end FrameSmooth

end DefinableGradient.NormalChart
