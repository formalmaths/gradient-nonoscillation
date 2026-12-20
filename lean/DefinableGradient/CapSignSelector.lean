module

public import DefinableGradient.CapSquareOriginal

/-! # Selector derivative and positive label slope -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Downward
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : ComparisonData) {y : Point (D.C.m + 1)} {s : ℝ}
  {z : Point D.C.k}
local notation "μ" => D.C.m + 1
local notation "κ₀" => D.C.k.val
local notation "∂s" => deriv (fun r ↦ D.F (y,r)) s
local notation "Jσ" => jacobian (fun x ↦ D.σ (x,s)) y

/-- Lemma 5.13 (nri:cap:sign, eq:cap-base-gradient). The selector
derivative is an entry of Γ and satisfies the corresponding operator bound. -/
theorem selector (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius) :
    (∀ c, ‖toEuclideanLin Jσ c‖ ≤ D.Γ y s c) ∧ D.L.a y * ‖Jσ‖ ≤ D.b := by
  have hr (c : Point μ) : ‖toEuclideanLin Jσ c‖ ≤ D.Γ y s c := by
    rw [jacobian, LinearEquiv.apply_symm_apply]
    exact ((Square.gamma_le D).mp le_rfl).2.2.1
  refine ⟨hr,?_⟩
  have ht := (Square.domain D hy).2.2.2
  have hb := (Square.constants D).2.2.2.2.2
  rw [← le_div_iff₀' ht,l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro c
  rw [div_mul_eq_mul_div,le_div_iff₀' ht]
  exact (mul_le_mul_of_nonneg_left (hr c) ht.le).trans
    ((D.bounds y hy s hs c).2.2.2.trans (min_le_left _ _))

/-- Lemma 5.13 (nri:cap:sign, nri:cap:selector). Use the positive
selector derivative, Cauchy–Schwarz, and 2k ≤ Λ. -/
theorem slope (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius) :
    0 < ∂s ∧ ∂s ≤ D.Λ * ‖D.P (y,s)‖ ∧ 0 < ‖D.P (y,s)‖ := by
  obtain ⟨_,hp,he,hk⟩ := D.derivatives y (Square.domain D hy).1 s hs
  have hc := Square.constants D
  have ht := hk.trans hc.2.2.2.1
  have h : ∂s ≤ D.Λ * ‖D.P (y,s)‖ := by
    rw [he,mul_comm D.Λ]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  exact ⟨hp,h,pos_of_mul_pos_right (hp.trans_le h) (zero_le_one.trans
    (D.C.bounds.1.trans hc.2.1))⟩

#print axioms selector
#print axioms slope

end DefinableGradient.Bands.Downward
