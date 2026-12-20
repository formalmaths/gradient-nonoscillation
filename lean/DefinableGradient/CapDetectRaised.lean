module

public import DefinableGradient.CapDetectRadial

/-! # The raised row and the scaled witness -/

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
local notation "H₀" => toEuclideanLin (D.R y)ᵀ (EuclideanSpace.single j 1)
local notation "u₀" => toEuclideanLin G₀⁻¹ (toEuclideanLin (D.R y)ᵀ (EuclideanSpace.single j 1))
local notation "v₀" => (D.φ j y s)⁻¹ • (toEuclideanLin G₀⁻¹
  (toEuclideanLin (D.R y)ᵀ (EuclideanSpace.single j 1)))
local notation "d₀" => fderiv ℝ (fun x ↦ D.F (x,s)) y e₀

/-- Lemma 5.18 (nri:detect, eq:cap-dual).
The transposed matrix applied to a coordinate vector is the row. -/
theorem row_pair (z : Point m₀) :
    ⟪H₀,z⟫ = Lift.row D.R j y z := by
  rw [real_inner_comm,DiskMetric.pair_transpose,EuclideanSpace.inner_single_right]
  simp [Lift.row]

/-- Lemma 5.18 (nri:detect, eq:cap-dual). Pair the raised row
against the metric and use stability on the unit ball. -/
theorem raised (hy : y ∈ D.B) :
    (∀ z, ⟪u₀,g₀ z⟫ = Lift.row D.R j y z) ∧
    D.tangentNorm y u₀ = D.dualNorm y H₀ ∧ D.dualNorm y H₀ ≤ D.A := by
  obtain ⟨ho,hu,_,_⟩ := Square.domain D.toComparisonData hy
  have ht := ((Comparison.metric_bounds D.C D.L).1 _ hu).1
  refine ⟨fun z ↦ ?_,?_,?_⟩
  · have h := DiskMetric.pair_transpose G₀ u₀ z
    rw [← ht,raise_id D ho] at h
    exact h.trans (row_pair D z)
  · rw [ComparisonData.tangentNorm,raise_id D ho,real_inner_comm]
    rfl
  · obtain ⟨z,hz,he⟩ := dual_max D hy H₀
    rw [← he,row_pair]
    exact (D.stable y hy j 0 z hz).1

/-- Lemma 5.18 (nri:detect, eq:cap-connection-error).
The maximizing row has nonzero ratio and its rescaling lies
strictly inside the comparison ball. -/
theorem witness_size (hy : y ∈ D.B)
    (he : |D.φ j y s| = D.ratio y s) (hr : D.ratio y s ∈ Icc D.b (2 * D.b)) :
    ζ₀ ≠ 0 ∧ D.tangentNorm y v₀ ≤ D.A / D.b ∧ D.tangentNorm y v₀ < D.bound := by
  have hb := (Square.constants D.toComparisonData).2.2.2.2.2
  have hζ := hr.1.trans_eq he.symm
  have hp := hb.trans_le hζ
  have hn : D.tangentNorm y v₀ = |ζ₀|⁻¹ * D.tangentNorm y u₀ := by
    rw [ComparisonData.tangentNorm,map_smul,real_inner_smul_left,real_inner_smul_right,
      ← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_inv]
    rfl
  have h : D.tangentNorm y v₀ ≤ D.A / D.b := by
    rw [hn,← div_eq_inv_mul]
    have hu := (raised D (j := j) hy).2
    exact div_le_div₀ (zero_le_one.trans D.lower.1) (hu.1.trans_le hu.2) hb hζ
  refine ⟨abs_pos.mp hp,h,h.trans_lt ?_⟩
  rw [ComparisonData.bound]
  exact lt_add_of_pos_left _ zero_lt_one

#print axioms row_pair
#print axioms raised
#print axioms witness_size

end DefinableGradient.Bands.Detection
