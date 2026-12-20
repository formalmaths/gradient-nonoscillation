module

public import DefinableGradient.FootRoot
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Sign on the two sides of the unit sphere -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ψ : Point C.m × Point C.k → Point C.m)

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:sides). Apply the mean value
theorem to the radial ratio, which is one at radius one. -/
theorem sides {y} (hy : y ∈ C.U)
    (hφ : ∀ z ∈ enlarged C,
      phi C ψ (y, z) = phi C ψ (y, ‖z‖ • C.e) ∧ (‖z‖ = 1 → phi C ψ (y, z) = y))
    (hm : ∀ z ∈ C.D, (phi C ψ (y, z), C.a y • z) ∈ C.T)
    (hd : ∀ R ∈ Icc (0 : ℝ) (C.K + 1), 1 / 2 < deriv (radial C ψ y) R)
    {z} (hz : z ∈ C.D) :
    SignType.sign (C.a y * ‖z‖ - C.a (phi C ψ (y, z))) = SignType.sign (‖z‖ - 1) := by
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) (C.K + 1) := ⟨zero_le_one,by linarith [C.hK]⟩
  have hp (R) (hR : R ∈ Icc (0 : ℝ) (C.K + 1)) : 0 < deriv (radial C ψ y) R :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans (hd R hR)
  have hmono : StrictMonoOn (radial C ψ y) (Icc (0 : ℝ) (C.K + 1)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun R hR ↦ (differentiableAt_of_deriv_ne_zero (hp R hR).ne').continuousAt.continuousWithinAt)
      (fun R hR ↦ hp R (interior_subset hR))
  have hunit : radial C ψ y 1 = 1 := by
    have he := (hφ _ (axis_mem C h₁)).2 (by rw [one_smul,axis_norm])
    rw [radial,he,mul_one,mul_inv_cancel₀ (C.width.2.1 _ hy).ne']
  have hnorm : ‖z‖ ∈ Icc (0 : ℝ) (C.K + 1) := by
    rw [C.disk,Metric.mem_ball,dist_zero_right] at hz
    exact ⟨norm_nonneg _,hz.le⟩
  obtain ⟨he,hz₁⟩ := hφ _ (disk_subset C hz)
  have hpos := C.width.2.1 _ (C.tube.1 (hm z hz)).1
  have hr : radial C ψ y ‖z‖ = C.a y * ‖z‖ / C.a (phi C ψ (y,z)) := by
    rw [radial,← he,div_eq_mul_inv]
  rcases lt_trichotomy ‖z‖ 1 with h|h|h
  · have h' := hmono hnorm h₁ h
    rw [hunit,hr,div_lt_iff₀ hpos,one_mul] at h'
    rw [sign_neg (sub_neg.mpr h'),sign_neg (sub_neg.mpr h)]
  · rw [hz₁ h,h,mul_one,sub_self,sub_self]
  · have h' := hmono h₁ hnorm h
    rw [hunit,hr,lt_div_iff₀ hpos,one_mul] at h'
    rw [sign_pos (sub_pos.mpr h'),sign_pos (sub_pos.mpr h)]

#print axioms sides

end DefinableGradient.NormalChart.Foot
