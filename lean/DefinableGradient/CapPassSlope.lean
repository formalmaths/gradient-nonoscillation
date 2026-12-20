module

public import DefinableGradient.CapPassExtremum

/-! # Signed derivative at the one-sided contact -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Passage
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : ComparisonData) {y : Point (D.C.m + 1)} {r a b c : ℝ}
local notation "μ" => D.C.m + 1
local notation "κ₀" => D.C.k.val
local notation "V₀" => D.vEnd r y
local notation "P₀" => D.pEnd r y
local notation "t₀" => D.L.a y
local notation "L₀" => toEuclideanLin (D.R y)
local notation "R₀" => jacobian (D.σEnd r) y
local notation "Δ₀" => D.diff (D.E r)
local notation "ε₀" => (1 - 2 * r / D.radius)

/-- Lemma 5.15 (nri:cap:end, eq:cap-path). The signed one-sided
difference quotients are positive. The two sign factors cancel
because ε² = 1. -/
theorem nonnegative (hr : r ∈ ({0,D.radius} : Set ℝ)) (hc : c ∈ D.J)
    (he : Δ₀ c = 0) {γ : ℝ} (hg : 0 < γ)
    (hs : ∀ t ∈ Ioo 0 γ, c + ε₀ * t ∈ Icc a b ∧ 0 < ε₀ * Δ₀ (c + ε₀ * t)) :
    0 ≤ deriv Δ₀ c := by
  have hε : ε₀ ^ 2 = 1 := by
    rcases sign D hr with ⟨_,h⟩|⟨_,h⟩ <;> rw [h] <;> norm_num
  have h₁ : HasDerivAt (fun t : ℝ ↦ c + ε₀ * t) ε₀ 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul ε₀).const_add c)
  obtain ⟨ho,hd⟩ := regular D hr
  have h₂ := ((hd.contDiffAt (ho.mem_nhds
    (show c ∈ times D.C D.O from ⟨hc.1.1,D.restriction.2.2.1 hc.1.2⟩))).differentiableAt
      one_ne_zero).hasDerivAt
  have h₂' : HasDerivAt Δ₀ (deriv Δ₀ c) (c + ε₀ * 0) := by
    rw [mul_zero,add_zero]
    exact h₂
  have h₃ : HasDerivAt (fun t : ℝ ↦ ε₀ * Δ₀ (c + ε₀ * t)) (deriv Δ₀ c) 0 := by
    have h := (h₂'.comp 0 h₁).const_mul ε₀
    rw [mul_left_comm,← sq,hε,mul_one] at h
    exact h
  apply ge_of_tendsto h₃.tendsto_slope_zero_right
  filter_upwards [Ioo_mem_nhdsGT hg] with t ht
  simp only [zero_add,mul_zero,add_zero,he,sub_zero,smul_eq_mul]
  exact mul_nonneg (inv_pos.mpr ht.1).le (hs t ht).2.le

/-- Lemma 5.15 (nri:cap:end, eq:cap-passage). Membership of a time
in the cap region supplies the actual direction and energy. -/
theorem location (hc : c ∈ D.J) :
    c ∈ times D.C D.O ∧ D.C.ω c ∈ D.cap ∩ D.dirs (D.C.Q c) ∧
    D.C.energy c = D.L.f (D.C.Q c,D.C.ω c) := by
  obtain ⟨hz,he⟩ := Comparison.path_values D.C D.L hc.1.1
  exact ⟨⟨hc.1.1,D.restriction.2.2.1 hc.1.2⟩,⟨hc.2,hz⟩,he⟩

#print axioms nonnegative
#print axioms location

end DefinableGradient.Bands.Passage
