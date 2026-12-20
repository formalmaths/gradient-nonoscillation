module

public import DefinableGradient.ReturnExclusionRootOriginal
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), inversion on the closed unit disk -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data)

open Return.DiskWork
variable (A : Anchored)
local notation "𝕂" => Metric.closedBall (0 : Point A.k) 1

/-- Proposition 6.8 (prop:return), eq:return-inverted. In the chart,
membership in the closed unit disk is equivalent to the width inequality
at the foot. This includes equality in the width inequality. -/
theorem closed_iff {x : Point A.m} (hx : x ∈ A.W) {z : Point A.k} (hz : z ∈ A.D) :
    z ∈ 𝕂 ↔ ‖A.a x • z‖ ≤ A.a (A.b (x,z)) := by
  have hp := A.width.2.1 _ (A.baseW.1.1 hx)
  have hs := (A.anchor x hx z hz).2
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hp.le]
  rw [← not_lt,← not_lt]
  apply not_congr
  conv_lhs => rw [← sub_pos,← sign_eq_one_iff]
  conv_rhs => rw [← sub_pos,← sign_eq_one_iff,hs]

#print axioms closed_iff

/-- Proposition 6.8 (prop:return), eq:return-inverted. Intersect
the cover and type tests of Lemma 3.13, then use the sign identity
to retain the entire closed disk under the inverse. -/
theorem inverted :
    ContDiffOn ℝ 2 A.invθ (A.θ '' (A.W ×ˢ A.D)) ∧
    ∀ E ∈ A.family, ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ O ∈ A.family,
      ∀ u ∈ O, ∀ v ∈ 𝕂, (u,A.a u • v) ∈ A.θ '' (A.W ×ˢ 𝕂) ∧
        A.invθ (u,A.a u • v) ∈ E ×ˢ {z ∈ 𝕂 | ‖z - v‖ ≤ ε} := by
  refine ⟨A.inverse.2.2.1,?_⟩
  intro E hE ε hε
  obtain ⟨V,hV,hcover⟩ := A.cover
  obtain ⟨O,hO,htr⟩ := A.transfer E hE ε hε
  refine ⟨V ∩ O,A.complete_family.inter_mem hV hO,?_⟩
  intro u hu v hv
  have hp := A.width.2.1 _ (hV.1 hu.1)
  have hv' : ‖A.a u • v‖ ≤ A.a u := by
    rw [Metric.mem_closedBall,dist_zero_right] at hv
    rw [norm_smul,Real.norm_of_nonneg hp.le]
    exact mul_le_of_le_one_right hp.le hv
  obtain ⟨⟨x,z⟩,⟨hx,hz⟩,he⟩ := hcover _ hu.1 _ (hv'.trans (le_mul_of_one_le_left hp.le A.hK))
  have hinv : A.invθ (u,A.a u • v) = (x,z) := by rw [← he]; exact A.inverse.1 ⟨hx,hz⟩
  have hh := he
  rw [(A.lift.2.2 x hx z hz).2,Prod.mk.injEq] at hh
  have hclosed : z ∈ 𝕂 := (closed_iff A hx hz).mpr (by rw [hh.1,hh.2]; exact hv')
  obtain ⟨h₁,h₂⟩ := htr x hx z hz (by rw [hh.1]; exact hu.2)
  rw [hh.1,mul_smul,hh.2,inv_smul_smul₀ hp.ne'] at h₂
  rw [hinv]
  exact ⟨⟨(x,z),⟨hx,hclosed⟩,he⟩,h₁,hclosed,
    (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hp.le) (norm_nonneg _))).trans h₂⟩

#print axioms inverted

/-- Proposition 6.8 (prop:return), eq:return-slice. Evaluate the angular
identity on the full source annulus, including both endpoints. -/
theorem chart_slice (ha : ∀ y ∈ A.W, ∀ z ∈ A.D, A.b (y, z) = A.b (y, ‖z‖ • A.e))
    {x : Point A.m} (hx : x ∈ A.W) {R : ℝ} (hR : R ∈ Icc (1 / 2 : ℝ) 1)
    {z : Point A.k} (hz : ‖z‖ = 1) :
    A.θ (x,R • z) = (diskFoot A (x,R),(R * A.a x) • z) := by
  have hn : ‖R • z‖ = R := by
    rw [norm_smul,hz,mul_one,Real.norm_of_nonneg (by linarith [hR.1])]
  have hd : R • z ∈ A.D := by
    rw [A.disk,Metric.mem_ball,dist_zero_right,hn]
    linarith [A.hK,hR.2]
  rw [((chart_sides A ha hx).2 _ hd).1,hn,smul_smul,mul_comm]

#print axioms chart_slice

end DefinableGradient.Polar.Exclusion
