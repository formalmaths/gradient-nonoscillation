module

public import DefinableGradient.CapSignTrial

/-! # The small row ratios and the selected projection -/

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

/-- Lemma 5.13 (nri:cap:sign, eq:cap-row).
Control each row by the ratio, then take the Euclidean norm. -/
theorem rows (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius)
    (hu : D.ratio y s ≤ 2 * D.b) :
    D.L.a y * ‖toEuclideanLin (D.R y) (D.trial y s)‖ ≤
      2 * Real.sqrt (D.C.m + 1 : ℝ) * D.b * ∂s := by
  have ht := (Square.domain D hy).2.2.2
  have hb := (Square.constants D).2.2.2.2.2
  have hd := (slope D hy hs).1
  let x := D.L.a y • toEuclideanLin (D.R y) (D.trial y s)
  have hx (i : Fin μ) : |x i| ≤ 2 * D.b * ∂s := by
    have hi : |D.φ i y s| ≤ D.ratio y s :=
      le_csSup (finite_range _).bddAbove (mem_range_self i)
    have h := hi.trans hu
    rw [ComparisonData.φ,abs_div,abs_of_pos hd,div_le_iff₀ hd] at h
    exact h
  have h := FrameWeighted.column_bound x (by positivity) hx
  rw [show x = D.L.a y • toEuclideanLin (D.R y) (D.trial y s) from rfl,
    norm_smul,Real.norm_eq_abs,abs_of_pos ht,Nat.cast_add,Nat.cast_one] at h
  exact h.trans_eq (by ring)

/-- Lemma 5.13 (nri:cap:sign, eq:cap-project). The trial projection
and the correction by W−v contribute the two terms in the bound. -/
theorem projection (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius)
    (hu : D.ratio y s ≤ 2 * D.b) :
    D.L.a y * ‖toEuclideanLin (D.R y) (D.V (y, s))‖ ≤ D.Λ ^ 4 * D.b * ‖D.P (y, s)‖ := by
  have ht := (Square.domain D hy).2.2.2
  have hc := Square.constants D
  have hb := hc.2.2.2.2.2
  have hh := hc.2.1
  have hl := hc.1
  have hl' := zero_le_one.trans (D.C.bounds.1.trans hh)
  have hq : Real.sqrt (D.C.m + 1 : ℝ) ≤ D.Λ := by
    apply le_trans _ hc.2.2.2.2.1
    unfold Sections.K₁
    linarith [Real.sqrt_nonneg (D.C.m + 1 : ℝ)]
  have hr := (D.bounds y hy s hs 0).2.1
  have hm := Freezing.action hr (D.trial y s - D.V (y,s))
  have hn := norm_sub_le (toEuclideanLin (D.R y) (D.trial y s))
    (toEuclideanLin (D.R y) (D.trial y s - D.V (y,s)))
  rw [← map_sub,sub_sub_cancel] at hn
  have hd := (slope D hy hs).2.1
  calc
    _ ≤ D.L.a y * (‖toEuclideanLin (D.R y) (D.trial y s)‖ +
        D.Λ * ‖D.trial y s - D.V (y,s)‖) :=
      mul_le_mul_of_nonneg_left (hn.trans (add_le_add le_rfl hm)) ht.le
    _ ≤ 2 * Real.sqrt (D.C.m + 1 : ℝ) * D.b * ∂s + D.Λ * (D.C.H * D.b * ‖D.P (y,s)‖) := by
      rw [mul_add,mul_left_comm (D.L.a y) D.Λ]
      exact add_le_add (rows D hy hs hu) (mul_le_mul_of_nonneg_left (trial D hy hs).2 hl')
    _ ≤ 2 * D.Λ * D.b * (D.Λ * ‖D.P (y,s)‖) + D.Λ * (D.Λ * D.b * ‖D.P (y,s)‖) := by
      have := (slope D hy hs).1
      gcongr
    _ ≤ _ := by
      have h : 3 * D.Λ ^ 2 ≤ D.Λ ^ 4 := by
        have hx : 3 ≤ D.Λ ^ 2 := by nlinarith
        linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg D.Λ)]
      linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hb.le)
        (norm_nonneg (D.P (y,s)))]

#print axioms rows
#print axioms projection

end DefinableGradient.Bands.Downward
