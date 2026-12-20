module

public import DefinableGradient.ReturnCentralPayCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! # Estimating the lifted base gradient -/

@[expose] public section
noncomputable section
open Set
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Central
open Matrix NormalChart

variable {m k l p : ℕ} {a R μ γ κ K τ α ν lam π : ℝ} {A : Point k} {q de dH dχ X c : Point m}
  {G : Mat m} {L : Mat (m + 1)} {W : Point (m + 1)}
  {dζ : Point m × ℝ →L[ℝ] Point m × ℝ} {dψ : Point m →L[ℝ] Point l}
  {dj : Point m →L[ℝ] Point p} {dσ : Point m →L[ℝ] Point k}

/-- Lemma 6.4 (nri:central, eq:central-gradient). Subtract the reserved
covector from the implicit base identity, estimate the transposed
Jacobian and the gradient of χ, and apply the inverse metric. -/
theorem gradient_error (ha : 0 < a) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hα : 0 < α) (hG : ‖G⁻¹‖ ≤ α) (hν : ν = (2 * α)⁻¹ * τ * γ) (hl : 0 < lam)
    (hdisk : de = q + a • toEuclideanLin (toEuclideanLin.symm dσ.toLinearMap).transpose A)
    (hbase : dH = de - lam • dχ) (hscaled : a * max ‖dσ‖ ‖dχ‖ ≤ ν) (hA : a * ‖A‖ ≤ γ * lam) :
    let X := -toEuclideanLin G⁻¹ q
    a * ‖toEuclideanLin G⁻¹ dH + X‖ ≤ α * ν * (1 + γ) * lam ∧
      α * ν * (1 + γ) * lam ≤ τ * γ * lam := by
  intro X
  have hs := (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le).trans hscaled
  have hx := (mul_le_mul_of_nonneg_left (le_max_right _ _) ha.le).trans hscaled
  have hn := (mul_nonneg ha.le (norm_nonneg _)).trans hx
  let T := toEuclideanLin.symm dσ.toLinearMap
  have ht : ‖T‖ = ‖dσ‖ := by
    rw [l2_opNorm_def]
    change ‖(toEuclideanLin T).toContinuousLinearMap‖ = _
    unfold T
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hb := DiskMetric.transpose_bound T A
  rw [ht] at hb
  have he : dH - q = a • toEuclideanLin Tᵀ A - lam • dχ := by
    rw [hbase,hdisk]
    change q + a • toEuclideanLin Tᵀ A - lam • dχ - q = _
    abel
  have h₁ : a * ‖a • toEuclideanLin Tᵀ A‖ ≤ ν * (γ * lam) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    calc
      _ ≤ a * (a * (‖dσ‖ * ‖A‖)) := by gcongr
      _ = (a * ‖dσ‖) * (a * ‖A‖) := by ring
      _ ≤ _ := mul_le_mul hs hA (by positivity) hn
  have h₂ : a * ‖lam • dχ‖ ≤ ν * lam := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hl,mul_comm lam,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx hl.le
  have h₃ : a * ‖dH - q‖ ≤ ν * (1 + γ) * lam := by
    rw [he]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) ha.le).trans ?_
    rw [mul_add]
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  constructor
  · unfold X
    rw [← sub_eq_add_neg,← map_sub]
    calc
      _ ≤ a * (α * ‖dH - q‖) :=
        mul_le_mul_of_nonneg_left (Freezing.action hG _) ha.le
      _ = α * (a * ‖dH - q‖) := mul_left_comm _ _ _
      _ ≤ α * (ν * (1 + γ) * lam) := mul_le_mul_of_nonneg_left h₃ hα.le
      _ = _ := by ring
  · have heq : α * ν * 2 = τ * γ := by rw [hν]; field_simp
    rw [← heq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hγ.2]) (mul_nonneg hα.le hn)) hl.le

#print axioms gradient_error

end DefinableGradient.Return.Central
