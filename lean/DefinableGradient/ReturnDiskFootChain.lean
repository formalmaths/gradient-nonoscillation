module

public import DefinableGradient.ReturnDiskFootEstimate
public import DefinableGradient.QuadraticSecondSelection
import Mathlib.Tactic.Linarith

/-! # Lemma 6.5 (lem:return-work), chain and quotient rules for the additional observations -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.DiskWork
open Filter Topology MeasureTheory OMinimal Formula Minimum WithLp NormalChart

variable (C : Anchored) {W : Set (Point C.m)} {q : ℕ} {Z : Point C.m → Point q}
    {y : Point C.m} {R ε : ℝ}

/-- Lemma 6.5 (lem:return-work), Euclidean estimate for the observation
with its final scalar coordinate appended. -/
theorem append_bound (v : Point q) (t : ℝ) :
    ‖concatenate v (singletonCoord t)‖ ≤ ‖v‖ + |t| := by
  have he : ‖singletonCoord t‖ = |t| := Barrier.scalarIsometry.norm_map t
  have h := Fourth.norm_cat v (singletonCoord t)
  rw [he] at h
  nlinarith only [h,norm_nonneg v,abs_nonneg t,mul_nonneg (norm_nonneg v) (abs_nonneg t)]

#print axioms append_bound

/-- Lemma 6.5 (lem:return-work), the quotient and chain rules for the
radial derivative of eq:return-extra-list. -/
theorem extra_deriv (ho : IsOpen W) (hc : ContDiffOn ℝ 1 Z W)
    (h : (y, R) ∈ extraDomain C W) :
    let z := diskFoot C (y, R)
    let v := deriv (fun s ↦ diskFoot C (y, s)) R
    deriv (fun s ↦ extra C Z (y, s)) R = concatenate (fderiv ℝ Z z v)
      (singletonCoord (-(C.a y * fderiv ℝ C.a z v) / (C.a z)^2)) := by
  let z := diskFoot C (y, R)
  let v := deriv (fun s ↦ diskFoot C (y, s)) R
  have hz : z ∈ C.U := (foot_ball C h.1.1 h.1.2).1
  have ha := (C.width.1.contDiffAt (C.base.1.mem_nhds hz)).differentiableAt (by decide)
  have hZ := (hc.contDiffAt (ho.mem_nhds (show z ∈ W from h.2))).differentiableAt one_ne_zero
  have hb : HasDerivAt (fun s ↦ diskFoot C (y, s)) v R :=
    (foot_radial C h.1.1 h.1.2).differentiableAt.hasDerivAt
  have hd := (hasDerivAt_const R (C.a y)).div (ha.hasFDerivAt.comp_hasDerivAt R hb)
    (C.width.2.1 _ hz).ne'
  have hr : HasDerivAt (fun s ↦ C.a y * (C.a (diskFoot C (y, s)))⁻¹)
      (-(C.a y * fderiv ℝ C.a z v) / (C.a z)^2) R := by
    simp only [zero_mul,zero_sub] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall (fun s ↦ (div_eq_mul_inv _ _).symm))
  exact ((unpack q 1).symm.hasFDerivAt.comp_hasDerivAt R
    ((hZ.hasFDerivAt.comp_hasDerivAt R hb).prodMk
      (Barrier.scalarIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt R hr))).deriv

#print axioms extra_deriv

/-- Lemma 6.5 (lem:return-work), estimate the quotient-rule term using
the bound two for the ratio of the widths. -/
theorem ratio_bound {u w d M : ℝ} (hu : 0 < u) (hw : 0 < w)
    (h : u * w⁻¹ ≤ 2) (hd : |d| ≤ M) : |-(u*d) / w^2| ≤ 4 * (u⁻¹ * M) := by
  have h₂ : u^2 / w^2 ≤ 4 := by
    rw [← div_pow,div_eq_mul_inv]
    exact (pow_le_pow_left₀ (by positivity) h 2).trans (by norm_num)
  rw [abs_div,abs_neg,abs_mul,abs_of_pos hu,abs_of_pos (by positivity : 0 < w^2)]
  calc
    _ ≤ u * M / w^2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hu.le)
      (sq_nonneg _)
    _ = u^2 / w^2 * (u⁻¹ * M) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg (inv_nonneg.mpr hu.le)
      ((abs_nonneg _).trans hd))

#print axioms ratio_bound

/-- Lemma 6.5 (lem:return-work), apply the derivative estimates from
Lemma 3.8(iv) at the foot in the width ball. -/
theorem extra_bound (ho : IsOpen W) (hc : ContDiffOn ℝ 1 Z W)
    (h : (y, R) ∈ extraDomain C W)
    (hZ : C.a y * ‖fderiv ℝ Z (diskFoot C (y, R))‖ ≤ 1)
    (ha : ‖fderiv ℝ C.a (diskFoot C (y, R))‖ ≤ 1)
    (hr : extra C Z (y, R) (Fin.last q) ≤ 2) :
    ‖deriv (fun s ↦ extra C Z (y, s)) R‖ ≤
      5 * ((C.a y)⁻¹ * ‖deriv (fun s ↦ diskFoot C (y, s)) R‖) := by
  let z := diskFoot C (y, R)
  let v := deriv (fun s ↦ diskFoot C (y, s)) R
  have hu := C.width.2.1 y (C.baseW.1.1 h.1.1)
  have hw := C.width.2.1 z (foot_ball C h.1.1 h.1.2).1
  have hd : |fderiv ℝ C.a z v| ≤ ‖v‖ :=
    ((fderiv ℝ C.a z).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) ha)
  have hk : ‖fderiv ℝ Z z‖ ≤ (C.a y)⁻¹ := by
    rw [← one_div,le_div_iff₀ hu,mul_comm]
    exact hZ
  have h₁ := ((fderiv ℝ Z z).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hk (norm_nonneg v))
  rw [extra_last] at hr
  rw [extra_deriv C ho hc h]
  exact (append_bound _ _).trans ((add_le_add h₁ (ratio_bound hu hw hr hd)).trans
    (by change _ ≤ 5 * ((C.a y)⁻¹ * ‖v‖); linarith))

#print axioms extra_bound

end DefinableGradient.Return.DiskWork

