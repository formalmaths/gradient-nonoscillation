module

public import DefinableGradient.ReturnExclusionFieldConstantsData
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), the inequalities following eq:return-stability -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)

variable {k M : ℝ}

/-- Proposition 6.8 (prop:return), all five lower bounds on Λ. -/
theorem scale_bounds (k : ℝ) :
    8 ≤ scale C k ∧ C.H ≤ scale C k ∧ k ≤ scale C k ∧
      2 * (C.k.val : ℝ) ≤ scale C k ∧ 3 * kappa C ≤ scale C k := by
  simp [scale]

#print axioms scale_bounds

/-- Proposition 6.8 (prop:return), 0 < b < 1 from Λ ≥ 8. -/
theorem threshold_mem (k : ℝ) : threshold C k ∈ Ioo (0 : ℝ) 1 := by
  have h : 1 < scale C k := (by norm_num : (1 : ℝ) < 8).trans_le (scale_bounds C k).1
  have h' := one_lt_pow₀ h (by decide : 16 ≠ 0)
  exact ⟨inv_pos.mpr (zero_lt_one.trans h'),inv_lt_one_of_one_lt₀ h'⟩

#print axioms threshold_mem

/-- Proposition 6.8 (prop:return), the lower bound for κ and A. -/
theorem factor_bounds (hM : C.H ≤ M) : 1 ≤ kappa C ∧ 1 ≤ factor C M := by
  have ha : 1 ≤ Real.sqrt (C.m + 1 : ℝ) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_left (by positivity))
  have hk : 1 ≤ kappa C := one_le_mul_of_one_le_of_one_le (by norm_num) ha
  exact ⟨hk,one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (C.bounds.1.trans hM)) hk⟩

#print axioms factor_bounds

/-- Proposition 6.8 (prop:return), the strict comparison 0 < 3κγ < b. -/
theorem gamma_bounds (k : ℝ) :
    gamma C k ∈ Ioo (0 : ℝ) 1 ∧
      0 < 3 * kappa C * gamma C k ∧ 3 * kappa C * gamma C k < threshold C k := by
  have hk := (factor_bounds C (le_refl C.H)).1
  have hp := zero_lt_one.trans_le hk
  obtain ⟨hb,hu⟩ := threshold_mem C k
  have hg : 0 < gamma C k := by unfold gamma; positivity
  have he : 3 * kappa C * gamma C k = 3 / 4 * threshold C k := by
    unfold gamma
    field_simp
  have hl : 3 * kappa C * gamma C k < threshold C k := by
    rw [he]
    exact mul_lt_of_lt_one_left hb (by norm_num)
  have hle : gamma C k ≤ 3 * kappa C * gamma C k :=
    le_mul_of_one_le_left hg.le (by linarith)
  exact ⟨⟨hg,hle.trans_lt (hl.trans hu)⟩,hg.trans_le hle,hl⟩

#print axioms gamma_bounds

/-- Proposition 6.8 (prop:return), positivity of the stability constant,
ϑ, τ, and the slope 𝔩. -/
theorem stability_positive (k : ℝ) (hM : C.H ≤ M) :
    0 < stability C M ∧ 0 < theta C k M ∧
      0 < tolerance C k M ∧ 0 < slope C k M := by
  have hp := zero_lt_one.trans_le (C.bounds.1.trans hM)
  have ha := zero_lt_one.trans_le (factor_bounds C hM).2
  have hb := (threshold_mem C k).1
  have hβ : 0 < (C.β : ℝ) := by exact_mod_cast C.flow.hβ.1
  have he : 0 < ell C := Nat.succ_pos _
  have hk : 0 < stability C M := by unfold stability jet; positivity
  have ht : 0 < theta C k M := by unfold theta; positivity
  exact ⟨hk,ht,by unfold tolerance; positivity,by unfold slope; positivity⟩

#print axioms stability_positive

/-- Proposition 6.8 (prop:return), the exact division of ϑ between
the two error terms following eq:return-stability. -/
theorem stability_split (k : ℝ) (hM : C.H ≤ M) :
    tolerance C k M + 2 * threshold C k * (stability C M + 1) / slope C k M =
        theta C k M / 2 ∧ theta C k M / 2 < theta C k M := by
  obtain ⟨hK,ht,_,_⟩ := stability_positive C k hM
  have hb := (threshold_mem C k).1
  refine ⟨?_,half_lt_self ht⟩
  unfold tolerance slope
  field_simp
  ring

#print axioms stability_split

end DefinableGradient.Polar.Exclusion

