module

public import DefinableGradient.AngularCostConclusion

/-! # Angular coercivity on the levels used in the barrier proof -/

@[expose] public section
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace DefinableGradient.Barrier

/-- Lemma 2.58 (nri:s2:barrier). For a unit normal the
tangential projection contracts the norm. Its squared norm deficit is the
square of the discarded radial component. -/
theorem tangential_projection_bound {k : ℕ} {ω : Point k} (hω : ‖ω‖ = 1) (v : Point k) :
    ‖v - ⟪ω,v⟫ • ω‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm v ω,norm_smul,hω,mul_one,
    Real.norm_eq_abs,sq_abs]
  nlinarith [sq_nonneg ⟪ω,v⟫]

/-- Lemma 2.58 (nri:s2:barrier), pointwise step of nri:s2:level-p. Apply
Lemma 2.56 with A = 16L to the unit vector y/‖y‖, bound the tangential
projection by the full gradient, and clear the positive squared factors. -/
theorem level_point_of_angular (hang : AngularStatement)
    {S : OMinimal} {k : ℕ+} {R L : ℝ} {f : Point k → ℝ}
    (hR : 0 < R) (hL : 0 < L) (hc : ContDiffOn ℝ 1 f (Metric.ball 0 R))
    (hd : S.DefScalar (Metric.ball 0 R) f) :
    ∃ κ ∈ Ioc (0 : ℝ) 1, ∀ a ∈ Ioo 0 κ, ∃ η ∈ Ioo 0 R,
      ∀ y : Point k, 0 < ‖y‖ → ‖y‖ < η → f y = -‖y‖ ^ 2 / a →
        16 * L * ‖y‖ ^ 2 ≤ ‖gradient f y‖ ^ 2 * a ^ 2 := by
  obtain ⟨κ,hκ,hcut⟩ := hang S k R (16 * L) hR (by positivity) _ rfl f hc hd
  refine ⟨κ,hκ,?_⟩
  intro a ha
  obtain ⟨η,hη,hh⟩ := hcut a ha
  refine ⟨η,hη,?_⟩
  intro y hy hηy hf
  let ω := ‖y‖⁻¹ • y
  have hω : ‖ω‖ = 1 := by
    change ‖‖y‖⁻¹ • y‖ = 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hy.le),inv_mul_cancel₀ hy.ne']
  have hrec : ‖y‖ • ω = y := by
    change ‖y‖ • (‖y‖⁻¹ • y) = y
    rw [smul_smul,mul_inv_cancel₀ hy.ne',one_smul]
  have h := hh ‖y‖ ⟨hy,hηy⟩ ω hω (by rwa [hrec])
  simp only [hrec] at h
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hy.le),mul_pow,inv_pow,zpow_neg,zpow_ofNat] at h
  have ht := h.trans (mul_le_mul_of_nonneg_left (tangential_projection_bound hω (gradient f y))
    (inv_nonneg.mpr (sq_nonneg _)))
  rw [← div_eq_mul_inv,← div_eq_inv_mul] at ht
  exact (div_le_div_iff₀ (sq_pos_of_pos ha.1) (sq_pos_of_pos hy)).mp ht

#print axioms tangential_projection_bound
#print axioms level_point_of_angular

end DefinableGradient.Barrier
