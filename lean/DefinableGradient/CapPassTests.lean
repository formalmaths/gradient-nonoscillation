module

public import DefinableGradient.CapPassLoss

/-! # Uniform alternatives and vanishing endpoint gradients -/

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

/-- Lemma 5.15 (nri:cap:end, eq:cap-end-decision). Decide the three
endpoint tests on the common retained set, using the contact loss
on the actual endpoint fiber in the third case. -/
theorem alternatives (hy : y ∈ D.B) (hr : r ∈ ({0,D.radius} : Set ℝ))
    (hc : r ∈ closure {s ∈ Ioo 0 D.radius | D.ratio y s ≤ 2 * D.b}) :
    D.W ⊆ D.infEnd r ∨ D.W ⊆ D.zeroEnd r ∨ D.W ⊆ D.endTest r := by
  have hw := D.regularity.1 (D.regularity.2.2.2.1 hy)
  have decide (E) (he : E ∈ ({D.infEnd r,D.zeroEnd r,D.endTest r} : Set (Set (Point μ))))
      (h : y ∈ E) : D.W ⊆ E := by
    have ht : E ∈ D.tests := Or.inr (mem_iUnion₂.mpr ⟨r,hr,he⟩)
    exact (D.restriction.2.2.2 _ ht).resolve_right
      (Set.ne_empty_iff_nonempty.mpr ⟨y,hw,h⟩)
  by_cases hn : y ∈ D.infEnd r
  · exact Or.inl (decide _ (by simp) hn)
  right
  by_cases hz : y ∈ D.zeroEnd r
  · exact Or.inl (decide _ (by simp) hz)
  have hp := projection D hy hr hc hn
  have h₀ := angular_positive D hy hr hn hz hp
  right
  apply decide _ (by simp)
  refine ⟨⟨(Square.domain D hy).1,hn⟩,fun z h hm ↦ ?_⟩
  obtain ⟨ha,hb⟩ := loss D hy hr hn hp h₀ h hm
  exact sub_neg.mp (ha.trans_lt hb)

/-- Lemma 5.15 (nri:cap:end, eq:cap-end-norm).
A zero endpoint cost forces both recovered vectors to vanish
by positive definiteness, so the endpoint differential is zero. -/
theorem zero_rate (hr : r ∈ ({0,D.radius} : Set ℝ)) (hy : y ∈ D.zeroEnd r) (u : Point μ) :
    fderiv ℝ (D.E r) y u = 0 := by
  obtain ⟨⟨ho,hn⟩,he⟩ := hy
  have hu := (D.base.2.2 ho).1
  have ht := (Comparison.radius_data D.C D.L).2.1 y hu
  have hp := D.toCapData.metric_nonneg hu V₀
  rw [(D.trace r hr y ho).2.2,CapData.cost] at he
  have ht' : 0 < t₀ ^ (-2 : ℤ) := by positivity
  have hw : P₀ = 0 := by
    have h : ‖P₀‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith only [hp,he]) ht'
    exact norm_le_zero_iff.mp (by nlinarith only [h])
  rw [hw,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at he
  have hv : V₀ = 0 := by
    have hh := polar_spectral D.toBand hu V₀
    rw [he,mul_zero] at hh
    exact norm_le_zero_iff.mp (by nlinarith only [hh])
  rw [differential D hr ho hn,hv,hw]
  simp

#print axioms alternatives
#print axioms zero_rate

end DefinableGradient.Bands.Passage
