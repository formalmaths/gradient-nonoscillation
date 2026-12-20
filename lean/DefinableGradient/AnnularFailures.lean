module

public import DefinableGradient.Examples
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Failure of the annular bound in the two finite-endpoint examples

Propositions 9.4(vi) and 9.5(v) use the same pair of test points, with
a different transverse displacement in each example.
-/

@[expose] public section
noncomputable section
open Matrix WithLp Set
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.Examples

/-- Propositions 9.4(vi), 9.5(v). The test points are (x,0) and (x,y). -/
theorem test_distances {x : ℝ} (hx : 0 < x) (y : Point 2) :
    ‖triple x 0‖ = x ∧ ‖triple x 0 - triple x y‖ = ‖y‖ := by
  constructor
  · apply (sq_eq_sq₀ (by positivity) hx.le).mp
    rw [Shear.sq3]
    simp [triple]
  · apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Shear.sq3, Shear.sq2]
    simp [triple]

/-- Propositions 9.4(vi), 9.5(v). Choose x with L x^β < 1. -/
theorem small_radius (L ε β : ℝ) (hL : 0 < L) (hε : 0 < ε) (hβ : 0 < β) :
    ∃ x : ℝ, 0 < x ∧ x < ε ∧ x < 1 / 4 ∧ L * x^β < 1 := by
  let R := (L⁻¹)^β⁻¹
  have hr : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hε (lt_min (by norm_num : (0:ℝ) < 1 / 4) hr))
  obtain ⟨he,hq,hxR⟩ := (lt_min_iff.mp hx').imp_right lt_min_iff.mp
  refine ⟨x,hx,he,hq,?_⟩
  have h := Real.rpow_lt_rpow hx.le hxR hβ
  rw [show R = L⁻¹ ^ β⁻¹ from rfl, Real.rpow_inv_rpow (by positivity) hβ.ne'] at h
  exact (mul_lt_mul_of_pos_left h hL).trans_eq (mul_inv_cancel₀ hL.ne')

/-- Propositions 9.4(vi), 9.5(v). If the test displacement has norm r and
the metric jump is at least r/x, the proposed bound fails. -/
theorem annular_test (M : Point 3 → Mat 3)
    (h : ∀ x : ℝ, 0 < x → x < 1 / 4 →
      ∃ y : Point 2, 0 < ‖y‖ ∧ 2 * ‖y‖ ≤ x ∧
        x⁻¹ * ‖y‖ ≤ ‖M (triple x 0) - M (triple x y)‖) :
    FailsAnnular M := by
  intro L ε β hL hε hβ
  obtain ⟨x,hx,he,hq,hsmall⟩ := small_radius L ε β hL hε hβ
  obtain ⟨y,hy,hyx,hm⟩ := h x hx hq
  obtain ⟨hn,hd⟩ := test_distances hx y
  refine ⟨triple x 0, triple x y, ?_⟩
  rw [hn, hd, Real.rpow_sub_one hx.ne']
  refine ⟨by positivity, hyx, he, lt_of_lt_of_le ?_ hm⟩
  apply mul_lt_mul_of_pos_right _ hy
  rw [← mul_div_assoc, ← one_div x]
  exact div_lt_div_of_pos_right hsmall hx

/-- Propositions 9.4(vi), 9.5(v). At y = r E(0) both examples satisfy the
same identity for the shear. Apply Lemma 9.3(iii) to get the jump. -/
theorem shear_jump {x r : ℝ} (hx : 0 < x)
    {v : Point 3 → Point 2} (hv : v (triple x 0) = 0)
    (hvr : v (triple x (r • Shear.E 0)) =
      x⁻¹ • Matrix.toEuclideanLin Shear.J (r • Shear.E 0)) :
    x⁻¹ * ‖r • Shear.E 0‖ ≤
      ‖(Shear.B ∘ v) (triple x 0) - (Shear.B ∘ v) (triple x (r • Shear.E 0))‖ := by
  refine le_trans ?_ (Shear.difference_lower (v (triple x 0))
    (v (triple x (r • Shear.E 0))))
  have hrot : ‖Matrix.toEuclideanLin Shear.J (r • Shear.E 0)‖ = ‖r • Shear.E 0‖ :=
    Shear.norm_rotation _
  rw [hv, hvr, zero_sub, norm_neg, norm_smul x⁻¹, Real.norm_of_nonneg (by positivity), hrot]

/-- Propositions 9.4(vi), 9.5(v). Norm of the transverse test vector. -/
theorem test_norm {r : ℝ} (hr : 0 < r) : ‖r • Shear.E 0‖ = r := by
  have he : ‖Shear.E 0‖ = 1 := by
    rw [vector_norm_eq, Fin.sum_univ_two]
    simp [Shear.E]
  rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr.le]

/-- Proposition 9.4(vi) (`nri:holderexample`). At y = x^k E(0), the
coefficient of Jy in the power shear equals 1/x. -/
theorem power_test {k : ℕ} (hk : 2 ≤ k) (v : Point 3 → Point 2)
    (hv : ∀ x y, triple x y ≠ 0 →
      v (triple x y) = (2 * x ^ (2 * k - 1) * (x ^ (2 * k) + ‖y‖ ^ 2)⁻¹) •
        Matrix.toEuclideanLin Shear.J y) :
    FailsAnnular (Shear.B ∘ v) := by
  apply annular_test
  intro x hx hq
  have hr : 0 < x^k := pow_pos hx k
  have hne (y : Point 2) : triple x y ≠ 0 := by
    intro h
    exact hx.ne' (congrArg (fun z : Point 3 ↦ z 0) h)
  refine ⟨x^k • Shear.E 0, by rw [test_norm hr]; exact hr, ?_, ?_⟩
  · rw [test_norm hr]
    have hpow := pow_le_pow_of_le_one hx.le (by linarith : x ≤ 1) hk
    nlinarith
  · apply shear_jump hx
    · rw [hv x 0 (hne 0), map_zero, smul_zero]
    · rw [hv x _ (hne _), test_norm hr, ← pow_mul, Nat.mul_comm k 2]
      have he : x ^ (2 * k) = x ^ (2 * k - 1) * x := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * k)]
      rw [he]
      congr 1
      field_simp
      ring

/-- Proposition 9.5(v) (`prop:flat-shear`). The flat width is small enough
for our test points. This quantitative estimate implies 2ρ(x) ≤ x. -/
theorem flat_width {x : ℝ} (hx : 0 < x) (hq : x < 1 / 4) :
    2 * Real.exp (-(x ^ 2)⁻¹ / 2) ≤ x := by
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hx.le)
  have h : 2 ≤ x * ((x ^ 2)⁻¹ / 2) := by
    field_simp
    linarith
  linarith

/-- Proposition 9.5(v) (`prop:flat-shear`). At y = ρ(x) E(0), the coefficient
of Jy in the flat shear also equals 1/x. -/
theorem flat_test (ρ : ℝ → ℝ)
    (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (v : Point 3 → Point 2) (hv : ∀ x y, x ≠ 0 → v (triple x y) =
      (2 * x⁻¹ * (ρ x) ^ 2 * ((ρ x) ^ 2 + ‖y‖ ^ 2)⁻¹) • Matrix.toEuclideanLin Shear.J y) :
    FailsAnnular (Shear.B ∘ v) := by
  apply annular_test
  intro x hx hq
  have hr : 0 < ρ x := by rw [hρ x hx.ne']; exact Real.exp_pos _
  refine ⟨ρ x • Shear.E 0, by rw [test_norm hr]; exact hr, ?_, ?_⟩
  · rw [test_norm hr, hρ x hx.ne']
    exact flat_width hx hq
  · apply shear_jump hx
    · rw [hv x 0 hx.ne', map_zero, smul_zero]
    · rw [hv x _ hx.ne', test_norm hr]
      congr 1
      field_simp
      ring

/-- Propositions 9.4(ii) and 9.5(ii). The metric is symmetric positive definite
at every point by Lemma 9.3(i), irrespective of the chosen shear field. -/
theorem shear_metric_values (v : Point 3 → Point 2) : MetricValues univ (Shear.B ∘ v) := by
  intro w _
  exact ⟨(Shear.shear_inverse (v w)).1, (Shear.shear_inverse (v w)).2.1⟩

/-- Proposition 9.4(ii,vi) (`nri:holderexample`). Only these two clauses are
asserted here. All hypotheses of Proposition 9.4 are retained. -/
theorem power_annular_failure (j : Mat 2) (e : ℝ → Point 2)
    (b : Point 2 → Mat 3) (h : Point 2 → Point 2)
    (hdata : Shear.ShearData j e b h)
    (k : ℕ+) (hk : 2 ≤ k.val) (α : ℝ) (_hα : α = 1 - 1 / (k : ℝ))
    (F : Point 3 → ℝ) (_hF : ∀ x y, F (triple x y) = (x ^ 2 + (k : ℝ) * ‖y‖ ^ 2) / 2)
    (v : Point 3 → Point 2) (_hv0 : v 0 = 0)
    (hv : ∀ x y, triple x y ≠ 0 →
      v (triple x y) = (2 * x ^ (2 * k.val - 1) * (x ^ (2 * k.val) + ‖y‖ ^ 2)⁻¹) •
        Matrix.toEuclideanLin j y)
    (M : Point 3 → Mat 3) (hM : M = b ∘ v)
    (a : ℝ → ℝ) (c : ℝ → Point 2) (θ : ℝ → Point 3)
    (_hθ : ∀ t ∈ Ioi (0 : ℝ), a t = Real.exp (-t) ∧ c t = Real.exp (-(k : ℝ) * t) • e (-t) ∧
      θ t = triple (a t) (c t)) :
    MetricValues univ M ∧ FailsAnnular M := by
  rw [hdata.rotation] at hv
  rw [hM, funext hdata.metric]
  exact ⟨shear_metric_values v, power_test hk v hv⟩

/-- Proposition 9.5(ii,v) (`prop:flat-shear`). Only these two clauses are
asserted here. All hypotheses of Proposition 9.5 are retained. -/
theorem flat_annular_failure (j : Mat 2) (e : ℝ → Point 2)
    (b : Point 2 → Mat 3) (h : Point 2 → Point 2)
    (hdata : Shear.ShearData j e b h)
    (S : OMinimal) (_hexp : S.DefScalar (n := 1) univ (fun w ↦ Real.exp (w 0)))
    (F : Point 3 → ℝ) (_hF : ∀ x y, F (triple x y) = x ^ 4 / 4 + ‖y‖ ^ 2 / 2)
    (ρ : ℝ → ℝ) (_hρ0 : ρ 0 = 0) (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (v : Point 3 → Point 2) (_hv0 : ∀ y, v (triple 0 y) = 0)
    (hv : ∀ x y, x ≠ 0 → v (triple x y) =
      (2 * x⁻¹ * (ρ x) ^ 2 * ((ρ x) ^ 2 + ‖y‖ ^ 2)⁻¹) • Matrix.toEuclideanLin j y)
    (M : Point 3 → Mat 3) (hM : M = b ∘ v)
    (a : ℝ → ℝ) (c : ℝ → Point 2) (θ : ℝ → Point 3)
    (_hθ : ∀ t ∈ Ioi (0 : ℝ), a t = (1 + 2 * t) ^ (-(1 : ℝ) / 2) ∧
      c t = ρ (a t) • e (Real.log (a t)) ∧ θ t = triple (a t) (c t)) :
    MetricValues univ M ∧ FailsAnnular M := by
  rw [hdata.rotation] at hv
  rw [hM, funext hdata.metric]
  exact ⟨shear_metric_values v, flat_test ρ hρ v hv⟩

#print axioms test_distances
#print axioms small_radius
#print axioms annular_test
#print axioms shear_jump
#print axioms test_norm
#print axioms power_test
#print axioms flat_width
#print axioms flat_test
#print axioms shear_metric_values
#print axioms power_annular_failure
#print axioms flat_annular_failure

end DefinableGradient.Examples
