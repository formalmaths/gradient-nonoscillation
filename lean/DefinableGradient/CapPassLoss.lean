module

public import DefinableGradient.CapPassTrace

/-! # Endpoint differential and strict loss at finite nonzero cost -/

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

/-- Lemma 5.15 (nri:cap:end, eq:cap-endpoint).
Evaluate the finite endpoint derivative on the velocity via the
two recovered gradient blocks. -/
theorem differential (hr : r ∈ ({0,D.radius} : Set ℝ)) (ho : y ∈ D.O)
    (hn : y ∉ D.infEnd r) (u : Point μ) :
    fderiv ℝ (D.E r) y u =
      ⟪V₀, toEuclideanLin (D.L.gbar y) u⟫ + ⟪P₀, toEuclideanLin R₀ u⟫ := by
  have he := ((recover_band_original D.toBand y ho r hr).2.2.2
    (finite_trace D hr ho hn)).2
  have ht := ((Comparison.metric_bounds D.C D.L).1 y (D.base.2.2 ho).1).1
  have hg := DiskMetric.pair_transpose (D.L.gbar y) V₀ u
  rw [← ht] at hg
  rw [← inner_gradient_left,he,inner_add_left,hg,real_inner_comm u (toEuclideanLin R₀ᵀ _),
    DiskMetric.pair_transpose,real_inner_comm P₀]

/-- Lemma 5.15 (nri:cap:end, eq:cap-end-loss).
Use 5.12 at the half-radius label with the endpoint derivative matrix. -/
theorem loss (hy : y ∈ D.B) (hr : r ∈ ({0,D.radius} : Set ℝ))
    (hn : y ∉ D.infEnd r) (hp : t₀ * ‖L₀ V₀‖ ≤ D.Λ ^ 4 * D.b * ‖P₀‖)
    (hw : 0 < ‖P₀‖) {z : Point κ₀} (hz : z ∈ D.fiber (D.E r) y)
    (hm : D.mEnd r y ≤ D.mass y z) :
    D.rate y z - fderiv ℝ (D.E r) y (D.L.Y (y,z)) ≤ -(t₀ ^ (-2 : ℤ)) * ‖P₀‖ ^ 2 / 4 ∧
      -(t₀ ^ (-2 : ℤ)) * ‖P₀‖ ^ 2 / 4 < 0 := by
  obtain ⟨ho,hu,_,ht⟩ := Square.domain D hy
  have hs : D.radius / 2 ∈ Ioo 0 D.radius := ⟨half_pos D.size.1,half_lt_self D.size.1⟩
  have hR (v : Point μ) : ‖toEuclideanLin R₀ v‖ ≤ D.Γ y (D.radius / 2) v := by
    rw [jacobian,LinearEquiv.apply_symm_apply]
    exact ((Square.gamma_le D).mp le_rfl).2.2.2.1 r hr
  rw [(D.trace r hr y ho).2.2] at hm
  let δ := D.vec y z - V₀
  let x := ⟪δ,toEuclideanLin (D.L.gbar y) δ⟫ +
    t₀ ^ (-2 : ℤ) * (‖D.L.p (y,z)‖ ^ 2 + ‖P₀‖ ^ 2)
  have hx : t₀ ^ (-2 : ℤ) * ‖P₀‖ ^ 2 ≤ x :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)).trans
      (le_add_of_nonneg_left (D.toCapData.metric_nonneg hu δ))
  have h₀ : 0 < t₀ ^ (-2 : ℤ) * ‖P₀‖ ^ 2 := by positivity
  have he := Real.sq_sqrt (h₀.le.trans hx)
  have h := (square_original D y hy _ hs z hz.1 V₀ P₀ R₀ hR hp hm
    (Real.sqrt x) (Real.sqrt_nonneg _) he).2.2.2
  rw [differential D hr ho hn]
  rw [he] at h
  exact ⟨h.trans (by linarith only [hx]),by linarith only [h₀]⟩

#print axioms differential
#print axioms loss

end DefinableGradient.Bands.Passage
