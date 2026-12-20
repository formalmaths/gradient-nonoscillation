module

public import DefinableGradient.CapDetectRaised

/-! # The connection error on the metric unit ball -/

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
local notation "Hj" => Lift.row D.R j y
local notation "∇H" => dualRow D.L.gbar D.R j y
local notation "Γ₀" => Lift.correction D.L.gbar y
local notation "F₀" => (fun x ↦ D.F (x,s))
local notation "h₀" => hessian D.L.gbar (fun x ↦ D.F (x,s)) y

/-- Lemma 5.18 (nri:detect, eq:cap-row). Control the supremum
over all rows using the maximizing coordinate. -/
theorem row_max (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius) (he : |ζ₀| = D.ratio y s) :
    t₀ * sSup (range (fun i ↦ |Lift.row D.R i y w₀|)) ≤ γ₀ * |ζ₀| := by
  have ht := (Square.domain D.toComparisonData hy).2.2.2
  have hγ := (Downward.slope D.toComparisonData hy hs).1
  rw [← le_div_iff₀' ht]
  apply csSup_le (range_nonempty _)
  rintro _ ⟨i,rfl⟩
  have hi : |D.φ i y s| ≤ D.ratio y s :=
    le_csSup (finite_range _).bddAbove (mem_range_self i)
  have h := hi.trans_eq he.symm
  conv_lhs at h => rw [ComparisonData.φ,abs_div,abs_of_pos hγ,abs_mul,abs_of_pos ht]
  rw [div_le_iff₀ hγ] at h
  rw [le_div_iff₀' ht,mul_comm γ₀]
  exact h

/-- Lemma 5.18 (nri:detect, eq:cap-connection-error).
The connection estimate evaluated at each vector of the metric
unit ball, the supremum formula of eq:cap-dual. -/
theorem connection (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius) (he : |ζ₀| = D.ratio y s)
    (z : Point m₀) (hz : ⟪z, g₀ z⟫ ≤ 1) :
    t₀ * |t₀ * ∇H w₀ z + d₀ * Hj z| ≤ D.K * γ₀ * |ζ₀| := by
  have ht := (Square.domain D.toComparisonData hy).2.2.2
  have hk := zero_le_one.trans D.lower.2
  have ha : Lift.last w₀ = d₀ := ((radial D hy s).1 w₀).symm.trans (radial D hy s).2.2
  have h := (D.stable y hy j w₀ z hz).2
  rw [ha] at h
  exact (mul_le_mul_of_nonneg_left h ht.le).trans (by
    rw [mul_left_comm,mul_assoc D.K]
    exact mul_le_mul_of_nonneg_left (row_max D hy hs he) hk)

#print axioms row_max
#print axioms connection

end DefinableGradient.Bands.Detection
