module

public import DefinableGradient.CapObserveRestrict
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Recovering the derivative of the unnormalized radius -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Control
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Levels.Choice WithLp
variable (B : Sections)
local notation "μ" => B.C.m + 1
local notation "κ" => B.C.k.val
local notation "ℓ" => (Subtype.mk μ (Nat.succ_pos _) : ℕ+)
local notation "κ₂" => (Subtype.mk (κ + κ) (Nat.add_pos_left B.C.k.pos _) : ℕ+)

/-- Lemma 5.8 (lem:cap-controls, eq:cap-normalized-radius).
Differentiate the scalar normalization and bound its reciprocal derivative. -/
theorem radial_derivative {t : ℝ} (ht : t ∈ Icc (3 / 5 : ℝ) (9 / 10)) :
    HasDerivAt (fun x : ℝ ↦ (Real.sqrt (1 + x^2))⁻¹ * x)
      ((1 + t^2) ^ (-(3/2) : ℝ)) t ∧ (1 + t^2) ^ (3/2 : ℝ) ≤ 3 := by
  have hp : 0 < 1 + t^2 := by positivity
  constructor
  · have h := (((((hasDerivAt_id' t).pow 2).const_add (1 : ℝ)).rpow_const
      (p := -(1/2)) (Or.inl hp.ne')).mul (hasDerivAt_id' t))
    have he : (fun x : ℝ ↦ (Real.sqrt (1 + x^2))⁻¹ * x) =
        (fun x : ℝ ↦ (1 + x^2)^(-(1/2) : ℝ) * x) := by
      ext x
      rw [Real.rpow_neg (by positivity),← Real.sqrt_eq_rpow]
    rw [he]
    convert h using 1
    norm_num
    rw [show (-(1/2) : ℝ) = 1 + -(3/2) by norm_num,Real.rpow_add hp,Real.rpow_one]
    ring
  · have he : 1 + t^2 ≤ 2 := by nlinarith [ht.1,ht.2]
    refine (Real.rpow_le_rpow hp.le he (show (0 : ℝ) ≤ 3/2 by norm_num)).trans ?_
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num,Real.rpow_add (by norm_num),Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Lemma 5.8 (lem:cap-controls, eq:cap-lift-input). The factor
(1 + u²)^(3/2) costs at most three on the specified interval. -/
theorem radius_bound {W : Set (Point B.C.m)} (ho : IsOpen W)
    {u θ : Point μ → ℝ} (hu : ContDiffOn ℝ 1 u (Lift.cylinder W (Ioi 0)))
    {y : Point μ} (hy : y ∈ Lift.cylinder W (Ioi 0)) (hy' : y ∈ B.C.polarDomain)
    (ht : u y ∈ Icc (3 / 5 : ℝ) (9 / 10))
    (he : ∀ w ∈ Lift.cylinder W (Ioi 0), θ w = (Real.sqrt (1 + u w ^ 2))⁻¹ * u w)
    {v : Point μ} {l : ℝ}
    (hh : B.L.a y * |fderiv ℝ θ y v| ≤ 16 * Real.sqrt (B.C.m + 1 : ℝ) * l) :
    B.L.a y * |fderiv ℝ u y v| ≤ B.K₁ * l := by
  have hb : Continuous (Lift.base (m := B.C.m)) := (unpack B.C.m 1).continuous.fst
  have hs : Continuous (Lift.last (m := B.C.m)) :=
    (EuclideanSpace.proj (Fin.last B.C.m) : Point μ →L[ℝ] ℝ).continuous
  have hO : IsOpen (Lift.cylinder W (Ioi 0)) :=
    (ho.preimage hb).inter (isOpen_Ioi.preimage hs)
  have hd := (hu.contDiffAt (hO.mem_nhds hy)).differentiableAt one_ne_zero
  obtain ⟨h,h₃⟩ := radial_derivative ht
  have hθ := (h.comp_hasFDerivAt y hd.hasFDerivAt).congr_of_eventuallyEq
    (f₁ := θ) ((hO.eventually_mem hy).mono he)
  have ha := (Polar.Comparison.radius_data B.C B.L).2.1 y hy'
  have hp : 0 < 1 + u y ^ 2 := by positivity
  calc
    _ = (1 + u y ^ 2) ^ (3/2 : ℝ) * (B.L.a y * |fderiv ℝ θ y v|) := by
      have h' : fderiv ℝ θ y v = (1 + u y ^ 2) ^ (-(3/2) : ℝ) * fderiv ℝ u y v :=
        DFunLike.congr_fun hθ.fderiv v
      rw [h',Real.rpow_neg hp.le,
        abs_mul,abs_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos hp (3/2 : ℝ)))]
      field_simp
    _ ≤ 3 * (16 * Real.sqrt (B.C.m + 1 : ℝ) * l) :=
      mul_le_mul h₃ hh (mul_nonneg ha.le (abs_nonneg _)) (by norm_num)
    _ = _ := by unfold Sections.K₁; ring

#print axioms radial_derivative
#print axioms radius_bound

end DefinableGradient.Bands.Control
