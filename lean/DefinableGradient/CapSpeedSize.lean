module

public import DefinableGradient.CapSpeedMomentum

/-! # Angular norms, discrepancy and scaled field errors -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Speed
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : ComparisonData) {y : Point (D.C.m + 1)} {s : ℝ}
  {z : Point D.C.k}
local notation "μ" => D.C.m + 1
local notation "κ₀" => D.C.k.val
local notation "v₀" => D.V (y,s)
local notation "π₀" => ‖D.L.p (y,z)‖
local notation "w₀" => ‖D.P (y,s)‖
local notation "δ₀" => (D.vec y z - D.V (y,s))
local notation "γ₀" => (‖D.L.p (y,z)‖ + ‖D.P (y,s)‖)
local notation "g₀" => toEuclideanLin (D.L.gbar y)
local notation "t₀" => D.L.a y
local notation "L₀" => toEuclideanLin (D.R y)
local notation "Y₀" => D.L.Y (y,z)

/-- Lemma 5.14 (nri:speed, eq:cap-momentum). Cancel the positive
sum of the angular norms and compare them. -/
theorem angular (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius)
    (hz : z ∈ D.cap ∩ D.dirs y) (hf : D.L.f (y, z) = D.F (y, s))
    (hu : D.ratio y s ≤ 2 * D.b) :
    0 < π₀ ∧ w₀ ≤ 2 * π₀ ∧ γ₀ ≤ 3 * π₀ := by
  have hw := (Downward.slope D hy hs).2.2
  have hγ : 0 < γ₀ := add_pos_of_nonneg_of_pos (norm_nonneg _) hw
  have ha : w₀ - π₀ ≤ D.Λ ^ 6 * D.b * γ₀ := by
    apply le_of_mul_le_mul_right _ hγ
    rw [mul_assoc _ γ₀,← sq]
    exact momentum D hy hs hz hf hu
  have hb : D.Λ ^ 6 * D.b ≤ 1/3 := (Square.small_power D (by decide)).trans (by norm_num)
  have hh := ha.trans (mul_le_mul_of_nonneg_right hb hγ.le)
  exact ⟨by linarith only [hw,hh],by linarith only [hh],by linarith only [hh]⟩

/-- Lemma 5.14 (nri:speed). Bound tS using the scaled quadratic
estimate and the two consequences of the momentum inequality. -/
theorem size (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius)
    (hz : z ∈ D.cap ∩ D.dirs y) (hf : D.L.f (y, z) = D.F (y, s))
    (hu : D.ratio y s ≤ 2 * D.b)
    {S : ℝ} (he : S ^ 2 = ⟪D.vec y z - D.V (y, s), toEuclideanLin (D.L.gbar y)
        (D.vec y z - D.V (y, s))⟫ +
      D.L.a y ^ (-2 : ℤ) * (‖D.L.p (y, z)‖ ^ 2 + ‖D.P (y, s)‖ ^ 2)) :
    t₀ * S ≤ 4 * π₀ := by
  have ht := (Square.domain D hy).2.2.2
  have hΛ := zero_le_one.trans (D.C.bounds.1.trans (Square.constants D).2.1)
  have hb := (Square.constants D).2.2.2.2.2
  obtain ⟨hp,hw,hg⟩ := angular D hy hs hz hf hu
  have hh₁ : D.Λ ^ 3 * D.b ≤ 1 := (Square.small_power D (by decide)).trans (by norm_num)
  have hh₂ : D.b ≤ 1 := by
    simpa using (Square.small_power D (i := 0) (by decide)).trans (show (1:ℝ)/8 ≤ 1 by norm_num)
  have hh : D.Λ ^ 3 * D.b ^ 2 ≤ 1 := by
    rw [sq,← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) hh₂).trans hh₁
  have hq := (quadratic D hy (pair D hy hs hz hf hu).1).trans
    ((mul_le_of_le_one_left (sq_nonneg _) hh).trans (pow_le_pow_left₀ (by positivity) hg 2))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,he,mul_add,← mul_assoc (t₀ ^ 2) (t₀ ^ (-2 : ℤ)),_root_.zpow_neg,
    zpow_ofNat,mul_inv_cancel₀ (by positivity),one_mul]
  linarith only [hq,pow_le_pow_left₀ (norm_nonneg _) hw 2,sq_nonneg π₀]

/-- Lemma 5.14 (nri:speed, it:cap-errors). Use Lemma 5.12 for the
selected trial and multiply the field error estimate by t. -/
theorem scaled_errors (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius)
    (hz : z ∈ D.cap ∩ D.dirs y) (hf : D.L.f (y, z) = D.F (y, s))
    (hu : D.ratio y s ≤ 2 * D.b) :
    t₀ * (‖D.L.ePar (y,z)‖ + ‖D.L.ePerp (y,z)‖) ≤ 4 * D.Λ ^ 7 * D.b * π₀ := by
  obtain ⟨S,hS,_,he⟩ := Downward.discrepancy D hy hs z
  have ht := (Square.domain D hy).2.2.2
  have hb := (Square.constants D).2.2.2.2.2
  have hp := zero_le_one.trans (D.C.bounds.1.trans (Square.constants D).2.1)
  have h := (square_original D y hy s hs z hz v₀ (D.P (y,s)) _
    (Downward.selector D hy hs).1 (Downward.projection D hy hs hu)
    (Downward.selected_cost D hy hs hz hf) S hS.le he).1
  have ha := mul_le_mul_of_nonneg_left (size D hy hs hz hf hu he)
    (by positivity : 0 ≤ D.Λ ^ 7 * D.b)
  linarith only [ha,mul_le_mul_of_nonneg_left h ht.le]

#print axioms angular
#print axioms size
#print axioms scaled_errors

end DefinableGradient.Bands.Speed
