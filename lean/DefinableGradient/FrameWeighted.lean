module

public import DefinableGradient.FrameSegment
import Mathlib.Analysis.Real.Sqrt

/-! # A weighted derivative bound on a late open restriction in Lemma 2.46 -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.NormalChart
open Time Formula Minimum OMinimal
namespace FrameWeighted

variable {𝓢 : OMinimal} {m n : ℕ} {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m}
  {W U : Set (Point m)} {g : Point m → ℝ} {f : Point m → Point n}

/-- Lemma 2.46 (eq:chart:finalbound), column estimate from the coordinate bounds. -/
theorem column_bound (v : Point n) {C : ℝ} (hC : 0 ≤ C) (hv : ∀ i, |v i| ≤ C) :
    ‖v‖ ≤ Real.sqrt n * C := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
    mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _i : Fin n, C ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
    _ = _ := by simp

/-- Lemma 2.46 (eq:chart:finalbound), Cauchy–Schwarz converts the entry
estimates into the Euclidean operator norm bound. -/
theorem op_bound (L : Point m →L[ℝ] Point n) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ i : Fin m, ∀ j : Fin n,
      |L (EuclideanSpace.basisFun (Fin m) ℝ i) j| ≤ C) :
    ‖L‖ ≤ Real.sqrt m * (Real.sqrt n * C) := by
  apply L.opNorm_le_bound (by positivity)
  intro v
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  have hℓ : ∑ i, |v i| ≤ Real.sqrt m * ‖v‖ := by
    simpa [EuclideanSpace.norm_eq, Real.norm_eq_abs] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin m ↦ 1) (fun i ↦ |v i|)
  have he : L v = ∑ i, v i • L (e i) := by
    have h := congrArg L (e.sum_repr v)
    simpa only [map_sum, map_smul, e, EuclideanSpace.basisFun_repr] using h.symm
  rw [he]
  calc
    _ ≤ ∑ i, ‖v i • L (e i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, |v i| * (Real.sqrt n * C) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (column_bound _ hC (hL i)) (abs_nonneg _)
    _ = (∑ i, |v i|) * (Real.sqrt n * C) := (Finset.sum_mul _ _ _).symm
    _ ≤ (Real.sqrt m * ‖v‖) * (Real.sqrt n * C) := mul_le_mul_of_nonneg_right hℓ (by positivity)
    _ = _ := by ring

/-- Lemma 2.46 (eq:chart:partial), the derivative of a coordinate is the
corresponding projection of the derivative. -/
theorem D_coord {x : Point m} (hf : DifferentiableAt ℝ f x) (e : Point m) (j : Fin n) :
    D (fun y ↦ f y j) e x = fderiv ℝ f x e j := by
  let π := (EuclideanSpace.proj j : Point n →L[ℝ] ℝ)
  have h := π.hasFDerivAt.comp x hf.hasFDerivAt
  exact congrArg (fun L : Point m →L[ℝ] ℝ ↦ L e) h.fderiv

/-- Lemma 2.46 (nri:s2:frame), the bounded family of n scalar entries
gives the factor 4√m√n. In the paper the family has n = d² entries. -/
theorem precise (hm : 0 < m) (hn : 0 < n) (ht : IsTimeFilter J 𝓓)
    (hb : CompleteOpenType 𝓢 J 𝓓 J b) (hW : J ∩ b ⁻¹' W ∈ 𝓓) (ho : IsOpen W)
    (hd : 𝓢.DefSet W) (hf : 𝓢.DefMap W f) (hr : ContDiffOn ℝ 2 f W)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ y ∈ W, ∀ j : Fin n, |f y j| ≤ C) :
    ∃ U ⊆ W, IsOpen U ∧ 𝓢.DefSet U ∧ J ∩ b ⁻¹' U ∈ 𝓓 ∧
      ∀ u ∈ U, cappedDistance U u * ‖fderiv ℝ f u‖ ≤ Real.sqrt m * (Real.sqrt n * (4 * C)) := by
  obtain ⟨U, hU, huo, hud, hul, hs⟩ := signs hm hn ht hb hW ho hd hf hr
  refine ⟨U, hU, huo, hud, hul, ?_⟩
  intro u hu
  have hp : 0 < cappedDistance U u := (Set.ext_iff.mp (TransferBase.cap_domain huo) u).mp hu
  have hnorm : ‖cappedDistance U u • fderiv ℝ f u‖ =
      cappedDistance U u * ‖fderiv ℝ f u‖ := by
    rw [norm_smul, Real.norm_of_nonneg hp.le]
  rw [← hnorm]
  apply op_bound _ (by positivity)
  intro i j
  let e := EuclideanSpace.basisFun (Fin m) ℝ i
  change |cappedDistance U u * fderiv ℝ f u e j| ≤ _
  have hdiff := (hr.differentiableOn (by simp)).differentiableAt (ho.mem_nhds (hU hu))
  rw [abs_mul, abs_of_pos hp, ← D_coord hdiff]
  obtain ⟨s, a, hs', ha, h₁, h₂⟩ := hs j i
  exact partial_bound huo hu ((EuclideanSpace.basisFun (Fin m) ℝ).norm_eq_one i)
    ((contDiffOn_euclidean.mp hr j).mono hU) hs' ha h₁ h₂ (fun y hy ↦ hbound y (hU hy) j)

#print axioms column_bound
#print axioms op_bound
#print axioms D_coord
#print axioms precise

end FrameWeighted

/-- Lemma 2.46 (nri:s2:frame), eq:chart:sign through eq:chart:partial.
A bounded definable C² vector-valued map has bounded weighted derivative
on a definable open restriction visited on a filter member. -/
theorem weighted_map {𝓢 : OMinimal} {m n : ℕ} {J : Set ℝ} {𝓓 : Set (Set ℝ)}
    {b : ℝ → Point m} {W : Set (Point m)} {f : Point m → Point n}
    (hm : 0 < m) (hn : 0 < n) (ht : IsTimeFilter J 𝓓) (hb : CompleteOpenType 𝓢 J 𝓓 J b)
    (hW : J ∩ b ⁻¹' W ∈ 𝓓) (ho : IsOpen W) (hd : 𝓢.DefSet W) (hf : 𝓢.DefMap W f)
    (hr : ContDiffOn ℝ 2 f W) (hbound : Bornology.IsBounded (f '' W)) :
    ∃ U ⊆ W, IsOpen U ∧ 𝓢.DefSet U ∧ J ∩ b ⁻¹' U ∈ 𝓓 ∧
      ∃ C : ℝ, ∀ u ∈ U, cappedDistance U u * ‖fderiv ℝ f u‖ ≤ C := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbound
  have hl (y) (hy : y ∈ W) (j : Fin n) : |f y j| ≤ max 0 C := by
    rw [← Real.norm_eq_abs]
    exact ((PiLp.norm_apply_le _ _).trans (hC _ (mem_image_of_mem f hy))).trans (le_max_right _ _)
  obtain ⟨U, hU, huo, hud, hul, he⟩ :=
    FrameWeighted.precise hm hn ht hb hW ho hd hf hr (le_max_left 0 C) hl
  exact ⟨U, hU, huo, hud, hul, _, he⟩

#print axioms weighted_map

end DefinableGradient.NormalChart
