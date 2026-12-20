module

public import DefinableGradient.CoverDirection
public import DefinableGradient.CoverWhitney
public import DefinableGradient.BlockRotateRank
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Ring

/-! # Rotating a transverse direction to the vertical -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover
open OMinimal
variable {m n : ℕ}

/-- Lemma 2.37 (pre:cover). An orthogonal reflection takes a direction
to a vertical vector of the same length. -/
theorem rotate_axis (v : Point (m + 1)) :
    ∃ R : Point (m + 1) ≃ₗᵢ[ℝ] Point (m + 1),
      R v = concatenate (0 : Point m) (singletonCoord ‖v‖) := by
  have he : ‖v‖ = ‖concatenate (0 : Point m) (singletonCoord ‖v‖)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Fourth.norm_cat, norm_zero,
      zero_pow (by decide : 2 ≠ 0), zero_add, EuclideanSpace.norm_sq_eq (singletonCoord ‖v‖),
      Fin.sum_univ_one, Real.norm_eq_abs]
    exact (congrArg (fun t : ℝ ↦ t ^ 2) (abs_of_nonneg (norm_nonneg v))).symm
  exact ⟨_, Submodule.reflection_sub he⟩

/-- Lemma 2.37 (pre:cover). Evaluate the transversality inequality
at the exact coefficient removing the last coordinate. -/
theorem rotated_inverse {v : Point (m + 1)} (hv : v ≠ 0)
    {R : Point (m + 1) ≃ₗᵢ[ℝ] Point (m + 1)}
    (hr : R v = concatenate (0 : Point m) (singletonCoord ‖v‖))
    {K : ℝ} {p : Point (m + 1)} (hp : ∀ s : ℝ, |s| ≤ K * ‖p - s • v‖) :
    ‖R p‖ ≤ (1 + K * ‖v‖) * ‖fstCoord m 1 (R p)‖ := by
  let s := R p (Fin.last m) / ‖v‖
  have he : R (p - s • v) = concatenate (fstCoord m 1 (R p)) (0 : Point 1) := by
    rw [map_sub, map_smul, hr]
    ext i
    cases i using Fin.addCases with
    | left j =>
      simp only [PiLp.sub_apply, PiLp.smul_apply, concatenate, ofLp_toLp,
        Fin.append_left, PiLp.zero_apply, smul_zero, sub_zero]
      rfl
    | right j =>
      rw [Fin.fin_one_eq_zero j]
      simp only [PiLp.sub_apply, PiLp.smul_apply, concatenate, ofLp_toLp, Fin.append_right,
        PiLp.zero_apply, singletonCoord, smul_eq_mul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)).symm
  have hn : ‖p - s • v‖ = ‖fstCoord m 1 (R p)‖ := by
    rw [← R.norm_map (p - s • v), he, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      Fourth.norm_cat, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  rw [R.norm_map]
  calc
    ‖p‖ ≤ ‖p - s • v‖ + ‖s • v‖ := norm_le_norm_sub_add _ _
    _ = ‖p - s • v‖ + |s| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖p - s • v‖ + K * ‖p - s • v‖ * ‖v‖ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (hp s) (norm_nonneg _))
    _ = _ := by rw [hn]; ring

/-- Lemma 2.37 (pre:cover). A local transverse bound yields a local
vertical inverse estimate at every point in the rotated piece. -/
theorem rotate_transverse {A : Set (Point (m + 1))} {v : Point (m + 1)} (hv : v ≠ 0)
    {R : Point (m + 1) ≃ₗᵢ[ℝ] Point (m + 1)}
    (hr : R v = concatenate (0 : Point m) (singletonCoord ‖v‖))
    {K : ℝ} (ht : ∀ z ∈ A, Transverse A v K z) :
    ∀ z ∈ R '' A, LocalVertical (R '' A) (1 + K * ‖v‖) z := by
  have hm : MapsTo R.symm (R '' A) A := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [R.symm_apply_apply]
  intro z hz
  have hp := (R.symm.continuous.continuousWithinAt (x := z)).tendsto_nhdsWithin hm
  filter_upwards [hp.eventually (ht _ (hm hz))] with w hw
  have h := rotated_inverse hv hr hw
  rwa [map_sub, R.apply_symm_apply, R.apply_symm_apply] at h

/-- Lemma 2.37 (pre:cover). Orthogonal changes of coordinates preserve
the uniform local-to-global bound. -/
theorem Whitney.rotate {D : Set (Point n)} (hw : Whitney D)
    (R : Point n ≃ₗᵢ[ℝ] Point n) : Whitney (R '' D) := by
  intro K hK
  obtain ⟨C, hC, hh⟩ := hw K hK
  refine ⟨C, hC, ?_⟩
  intro f hf
  have h : LocalBound D (f ∘ R) K := by
    intro x hx
    have ht := (R.continuous.continuousWithinAt (x := x)).tendsto_nhdsWithin
      (mapsTo_image R D)
    filter_upwards [ht.eventually (hf _ (mem_image_of_mem _ hx))] with y hy
    rwa [← map_sub, R.norm_map] at hy
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [← map_sub, R.norm_map]
  exact hh _ h x hx y hy

#print axioms rotate_axis
#print axioms rotated_inverse
#print axioms rotate_transverse
#print axioms Whitney.rotate
end DefinableGradient.Cover
