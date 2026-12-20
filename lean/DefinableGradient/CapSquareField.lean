module

public import DefinableGradient.CapSquareShift

/-! # Testing the field errors on the polar base -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Square
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : ComparisonData) {y : Point (D.C.m + 1)} {s S : ℝ}
  {z w : Point D.C.k} {v : Point (D.C.m + 1)}
local notation "μ" => D.C.m + 1
local notation "κ₀" => D.C.k.val


/-- Lemma 5.12 (lem:cap-square, eq:cap-observation-control).
Test the derivative maximum on (c,0) and on the nonzero base. -/
theorem transverse (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius) :
    D.L.a y * max ‖fderiv ℝ D.C.N (Lift.base y)‖ (‖y‖ ^ ((D.C.β : ℝ)-1)) ≤ D.b := by
  obtain ⟨_,hu,_,ht⟩ := domain D hy
  have hb := (constants D).2.2.2.2.2
  have h (v : Point μ) := (D.bounds y hy s hs v).2.2.2.trans (min_le_left _ _)
  rw [← le_div_iff₀' ht]
  refine max_le (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun c ↦ ?_) ?_
  · let v := concatenate c (0 : Point 1)
    have hn : ‖v‖ = ‖c‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp [v,Fourth.norm_cat]
    have hd := ((gamma_le D (v := v) (y := y) (s := s)).mp le_rfl).1
    have he := (mul_le_mul_of_nonneg_left hd ht.le).trans (h v)
    rw [hn,show fstCoord D.C.m 1 v = c from fstCoord_concat _ _] at he
    rw [div_mul_eq_mul_div,le_div_iff₀' ht]
    exact he
  · have hn := norm_pos_iff.mpr ((Comparison.radius_data D.C D.L).2.2.2 _ hu)
    have hd := ((gamma_le D (v := y) (y := y) (s := s)).mp le_rfl).2.1
    rw [le_div_iff₀' ht]
    apply le_of_mul_le_mul_right _ hn
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hd ht.le).trans (h y)

/-- Lemma 5.12 (lem:cap-square, eq:cap-field-bound).
Bound the two summands in the field estimate by Γ and b/t. -/
theorem field_errors (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius)
    (hz : z ∈ D.cap ∩ D.dirs y) :
    ‖D.L.ePar (y,z)‖ + ‖D.L.ePerp (y,z)‖ ≤
      2 * D.κ * (D.L.a y * D.Γ y s (D.L.Y (y,z)) +
        D.b * (D.L.a y)⁻¹ * ‖D.L.p (y,z)‖) := by
  obtain ⟨_,_,he,ht⟩ := domain D hy
  have hk := zero_le_one.trans D.constants.1
  have hb := transverse D hy hs
  rw [← le_div_iff₀' ht,div_eq_mul_inv,max_le_iff] at hb
  obtain ⟨hn,hχ,_⟩ := (gamma_le D (y := y) (s := s) (v := D.L.Y (y,z))).mp le_rfl
  rw [(D.L.polar _ hz.2).1,fstCoord_concat,← (D.L.polar _ hz.2).1] at hn
  have hf := D.field_bound y hy z hz
  dsimp only at hf
  rw [← he] at hf
  refine hf.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add hn hχ) (mul_nonneg hk ht.le))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hb.2 hb.1) hk)
      (norm_nonneg _))).trans_eq ?_)
  ring

#print axioms transverse
#print axioms field_errors

end DefinableGradient.Bands.Square
