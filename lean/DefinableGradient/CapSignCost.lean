module

public import DefinableGradient.CapSignPath

/-! # Selected cost, label differential and positive discrepancy -/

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

/-- Lemma 5.13 (nri:cap:sign, eq:cap-square).
Use the nonnegative square root, bounded below by the strictly
positive selected angular contribution. -/
theorem discrepancy (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius) (z : Point κ₀) :
    ∃ S : ℝ, 0 < S ∧ ‖D.P (y, s)‖ ≤ D.L.a y * S ∧
      S ^ 2 = ⟪D.vec y z - D.V (y, s), toEuclideanLin (D.L.gbar y)
        (D.vec y z - D.V (y, s))⟫ +
      D.L.a y ^ (-2 : ℤ) * (‖D.L.p (y, z)‖ ^ 2 + ‖D.P (y, s)‖ ^ 2) := by
  have hu := (Square.domain D hy).2.1
  have ht := (Square.domain D hy).2.2.2
  have hh := D.toCapData.metric_nonneg hu (D.vec y z - D.V (y,s))
  let x := ⟪D.vec y z - D.V (y,s), toEuclideanLin (D.L.gbar y) (D.vec y z - D.V (y,s))⟫ +
    D.L.a y ^ (-2 : ℤ) * (‖D.L.p (y,z)‖ ^ 2 + ‖D.P (y,s)‖ ^ 2)
  have hx : 0 ≤ x := add_nonneg hh (by positivity)
  have he := Real.sq_sqrt hx
  have hw := (max_le_iff.mp (Square.sizes D hy (Real.sqrt_nonneg x) he).2).2
  exact ⟨_,pos_of_mul_pos_right ((slope D hy hs).2.2.trans_le hw) ht.le,hw,he⟩

/-- Lemma 5.13 (nri:cap:sign, eq:cap-minimum).
The prescribed pair has the selected cost, below the cost at every
actual direction on the level. -/
theorem selected_cost (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius)
    (hz : z ∈ D.cap ∩ D.dirs y) (hf : D.L.f (y, z) = D.F (y, s)) :
    D.cost y (D.V (y, s)) (D.P (y, s)) ≤ D.mass y z := by
  have h : (y,s) ∈ D.O ×ˢ Ioo 0 D.radius := ⟨(Square.domain D hy).1,hs⟩
  exact (D.selected _ h).2.1.symm.trans_le ((D.limit_data _ h).2 z hz hf)

/-- Lemma 5.13 (nri:cap:sign, eq:cap-base-gradient).
Pair the base gradient with any velocity. -/
theorem base_rate (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius) (v : Point μ) :
    fderiv ℝ (fun x ↦ D.F (x,s)) y v =
      ⟪D.V (y,s),toEuclideanLin (D.L.gbar y) v⟫ + ⟪D.P (y,s),toEuclideanLin Jσ v⟫ := by
  obtain ⟨ho,hu,_,_⟩ := Square.domain D hy
  have ht := ((Comparison.metric_bounds D.C D.L).1 y hu).1
  have hg := DiskMetric.pair_transpose (D.L.gbar y) (D.V (y,s)) v
  rw [← ht] at hg
  rw [← inner_gradient_left,(D.derivatives y ho s hs).1,inner_add_left,hg,
    real_inner_comm v (toEuclideanLin Jσᵀ _),DiskMetric.pair_transpose,
    real_inner_comm (D.P (y,s))]

#print axioms discrepancy
#print axioms selected_cost
#print axioms base_rate

end DefinableGradient.Bands.Downward
