module

public import DefinableGradient.FlatShearOriginalTransverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.5 (prop:flat-shear), global Hölder bound and failure on annuli -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Flat
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

variable {ρ : ℝ → ℝ} {v : Point 3 → Point 2} {x α : ℝ}

/-- Proposition 9.5 (prop:flat-shear, part (iv)).
Sum the two moduli along the longitudinal and transverse steps, including
the zero transverse field at x = 0, and use Lemma 9.3(iii). -/
theorem holder (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hv0 : ∀ y, v (triple 0 y) = 0)
    (hv : ∀ x y, x ≠ 0 → v (triple x y) =
      (2 * x⁻¹ * (ρ x) ^ 2 * ((ρ x) ^ 2 + ‖y‖ ^ 2)⁻¹) • rot y)
    (ha : α ∈ Ioo (0 : ℝ) 1) :
    ∃ L > (0 : ℝ), ∀ w z, ‖(B ∘ v) w - (B ∘ v) z‖ ≤ L * ‖w - z‖ ^ α := by
  let K := (2 * (4 / Real.exp 1)^2 + 2 / Real.exp 1)
  let C := (2 * (Real.exp 1 * (1 - α)) ^ (-(1 : ℝ) / 2))
  have hd := sub_pos.mpr ha.2
  have hK : 0 < K := by unfold K; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨3 * (K + 2 + C), by positivity, ?_⟩
  intro w z
  obtain ⟨x, y, rfl⟩ := triple_cases w
  obtain ⟨s, u, rfl⟩ := triple_cases z
  let D := ‖triple x y - triple s u‖ ^ α
  have he : triple x y - triple s u = triple (x - s) (y - u) := by
    ext i
    fin_cases i <;> rfl
  have hx : |x - s| ^ α ≤ D := by
    unfold D
    rw [he]
    exact Real.rpow_le_rpow (abs_nonneg _) (triple_bounds _ _).1 ha.1.le
  have hy : ‖y - u‖ ^ α ≤ D := by
    unfold D
    rw [he]
    exact Real.rpow_le_rpow (norm_nonneg _) (triple_bounds _ _).2 ha.1.le
  obtain ⟨hl, hc⟩ := longitudinal hρ hv0 hv ha x s y
  have ht : ‖v (triple s y) - v (triple s u)‖ ≤ C * D := by
    by_cases h : s = 0
    · rw [h, hv0, hv0, sub_zero, norm_zero]
      unfold D
      positivity
    obtain ⟨h₁, h₂, h₃⟩ := transverse hρ hv ha h y u
    exact h₁.trans (h₂.trans (h₃.trans (mul_le_mul_of_nonneg_left hy hC.le)))
  have hvv : ‖v (triple x y) - v (triple s u)‖ ≤ (K + 2 + C) * D := by
    rw [add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (v (triple s y)) _).trans (add_le_add
      (hl.trans (hc.trans (mul_le_mul_of_nonneg_left hx (by positivity)))) ht)
  have h₁ := unit_bound hρ hv0 hv (triple x y)
  have h₂ := unit_bound hρ hv0 hv (triple s u)
  rw [mul_assoc]
  exact (((shear_original _ _ _ _ shear_equations (v (triple x y))).2.2.1
    (v (triple s u))).2).trans (mul_le_mul (by linarith) hvv (norm_nonneg _) (by norm_num))

/-- Proposition 9.5 (prop:flat-shear, part (v)).
Test y = ρ(x) E(0). The ratio limit permits 2ρ(x) ≤ x simultaneously
with L x^β < 1, contradicting any annular bound. -/
theorem failure (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hv : ∀ x y, x ≠ 0 → v (triple x y) =
      (2 * x⁻¹ * (ρ x) ^ 2 * ((ρ x) ^ 2 + ‖y‖ ^ 2)⁻¹) • rot y) :
    FailsAnnular (B ∘ v) := by
  have hjump (x : ℝ) (hx : 0 < x) :
      0 < ρ x ∧ x⁻¹ * ρ x ≤
        ‖(B ∘ v) (triple x 0) - (B ∘ v) (triple x (ρ x • E 0))‖ := by
    have hr : 0 < ρ x := by rw [hρ _ hx.ne']; exact Real.exp_pos _
    refine ⟨hr, ?_⟩
    have hzero : v (triple x 0) = 0 := by rw [hv _ _ hx.ne', map_zero, smul_zero]
    have he : v (triple x (ρ x • E 0)) = x⁻¹ • rot (ρ x • E 0) := by
      rw [hv _ _ hx.ne', test_norm hr]
      congr 1
      field_simp
      ring
    simpa only [test_norm hr] using shear_jump hx hzero he
  intro L ε β hL hε hβ
  have hsmall := (ratio_zero hρ).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhdsWithin_iff.mp hsmall
  obtain ⟨x, hx, hxe, _, hl⟩ := small_radius L (min ε δ) β hL (lt_min hε hδ) hβ
  rw [lt_min_iff] at hxe
  obtain ⟨hr, hm⟩ := hjump x hx
  have h := hd (show x ∈ Metric.ball 0 δ ∩ ({0} : Set ℝ)ᶜ from
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx]; exact hxe.2, hx.ne'⟩)
  change |x|⁻¹ * ρ x < 1 / 2 at h
  rw [abs_of_pos hx, ← div_eq_inv_mul, div_lt_div_iff₀ hx (by norm_num : (0 : ℝ) < 2)] at h
  obtain ⟨hn, hvd⟩ := test_distances hx (ρ x • E 0)
  refine ⟨triple x 0, triple x (ρ x • E 0), ?_⟩
  rw [hn, hvd, test_norm hr, Real.rpow_sub_one hx.ne']
  refine ⟨by positivity, by linarith, hxe.1, lt_of_lt_of_le ?_ hm⟩
  apply mul_lt_mul_of_pos_right _ hr
  rw [← mul_div_assoc, ← one_div x]
  exact div_lt_div_of_pos_right hl hx

#print axioms holder
#print axioms failure

end DefinableGradient.Examples.Flat
