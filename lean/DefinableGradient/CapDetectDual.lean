module

public import DefinableGradient.CapHessOriginal

/-! # The dual norm of the comparison metric -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Detection
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar WithLp InnerProductSpace
variable (D : HessianData) {y : Point (D.C.m + 1)} {s : ℝ} {j : Fin (D.C.m + 1)}
local notation "m₀" => D.C.m + 1
local notation "G₀" => D.L.gbar y
local notation "g₀" => toEuclideanLin (D.L.gbar y)
local notation "t₀" => D.L.a y
local notation "γ₀" => deriv (fun r ↦ D.F (y,r)) s
local notation "ζ₀" => D.φ j y s
local notation "w₀" => D.trial y s
local notation "e₀" => (EuclideanSpace.single (Fin.last D.C.m) (1 : ℝ) : Point m₀)

/-- Lemma 5.18 (nri:detect, eq:cap-dual). The pairing is bounded
by the dual norm on the metric unit ball. -/
theorem dual_pair (hy : y ∈ D.B) (p z : Point m₀) (hz : ⟪z, g₀ z⟫ ≤ 1) :
    |⟪p,z⟫| ≤ D.dualNorm y p := by
  have hu := (Square.domain D.toComparisonData hy).2.1
  have hg := ((Comparison.metric_bounds D.C D.L).1 _ hu).2
  have h : |⟪p,z⟫| ≤ D.dualNorm y p * Real.sqrt ⟪z, g₀ z⟫ := by
    unfold ComparisonData.dualNorm
    simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    rw [dotProduct_comm z.ofLp,dotProduct_comm _ p.ofLp,
      dotProduct_comm (g₀ z).ofLp z.ofLp]
    exact Cap.dual_bound G₀ hg p z
  exact h.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hz))

/-- Lemma 5.18 (nri:detect, eq:cap-dual). Normalize the raised
covector to attain the supremum, using zero if its dual norm is zero. -/
theorem dual_max (hy : y ∈ D.B) (p : Point m₀) :
    ∃ z : Point m₀, ⟪z, g₀ z⟫ ≤ 1 ∧ |⟪p,z⟫| = D.dualNorm y p := by
  have hu := (Square.domain D.toComparisonData hy).2.1
  have hg := ((Comparison.metric_bounds D.C D.L).1 _ hu).2
  let a := D.dualNorm y p
  let u := toEuclideanLin G₀⁻¹ p
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hn : 0 ≤ ⟪p,u⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    exact hg.inv.posSemidef.dotProduct_mulVec_nonneg _
  have hs : a ^ 2 = ⟪p,u⟫ := Real.sq_sqrt hn
  have he : g₀ u = p := by
    rw [show u = toEuclideanLin G₀⁻¹ p from rfl,← Rotation.act_mul,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),Rotation.act_one]
  rcases ha.eq_or_lt with h|h
  · refine ⟨0,by simp,?_⟩
    rw [inner_zero_right,abs_zero]
    exact h
  refine ⟨a⁻¹ • u,?_,?_⟩
  · rw [map_smul,he,real_inner_smul_left,real_inner_smul_right,real_inner_comm,← hs]
    exact le_of_eq (by field_simp)
  · rw [real_inner_smul_right,← hs,abs_of_pos (by positivity)]
    change a⁻¹ * a ^ 2 = a
    field_simp

/-- Lemma 5.18 (nri:detect, eq:cap-dual). Dual norm as the supremum
of the absolute evaluations on the metric unit ball. -/
theorem dual_sup (hy : y ∈ D.B) (p : Point m₀) :
    D.dualNorm y p = sSup ((fun z ↦ |⟪p,z⟫|) '' {z | ⟪z, g₀ z⟫ ≤ 1}) := by
  obtain ⟨z,hz,he⟩ := dual_max D hy p
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨z,hz,he⟩,?_⟩
  rintro _ ⟨c,hc,rfl⟩
  exact dual_pair D hy p c hc

#print axioms dual_pair
#print axioms dual_max
#print axioms dual_sup

end DefinableGradient.Bands.Detection
