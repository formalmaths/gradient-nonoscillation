module

public import DefinableGradient.SliceRatio
public import DefinableGradient.ScalarCounts

/-! # Signed graph quotients in the minimal graph argument -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient
open Time Formula OMinimal Blocks

namespace SliceLimit
variable {J : Set ℝ} {𝓓 : Set (Set ℝ)} {n : ℕ} {w Δ : ℝ → Point n} {e : ℝ → Point 1}

/-- Lemma 2.44 (lem:minimal-graph), eq:graph-lift. The norm of the lifted
difference is bounded by the sum of the scalar and height differences. -/
theorem lift_difference (K : ℝ) (hd : ∀ t, ‖Δ t‖ ≤ K * |e t 0|) (t : ℝ) :
    ‖concatenate (e t) (w t + Δ t) - concatenate (0 : Point 1) (w t)‖ ≤
      (1 + K) * |e t 0| := by
  rw [Fourth.cat_sub, sub_zero, add_sub_cancel_left, add_mul, one_mul]
  apply le_trans _ (add_le_add le_rfl (hd t))
  apply le_of_sq_le_sq _ (add_nonneg (abs_nonneg _) (norm_nonneg _))
  rw [Fourth.norm_cat, EuclideanSpace.norm_sq_eq (e t), Fin.sum_univ_one,
    Real.norm_eq_abs, add_sq]
  nlinarith only [mul_nonneg (abs_nonneg (e t 0)) (norm_nonneg (Δ t))]

/-- Lemma 2.44 (lem:minimal-graph), eq:graph-sign. Positivity of the
normalizing radius transfers the sign of the limiting first component. -/
theorem signed_component (ht : IsTimeFilter J 𝓓) {a : ℝ} {r : ℝ → ℝ} (hn : a ≠ 0)
    (hr : ∀ᶠ t in along ht, 0 < r t)
    (ha : Tendsto (fun t ↦ (r t)⁻¹ * e t 0) (along ht) (𝓝 a)) :
    ∀ᶠ t in along ht, 0 < a * e t 0 := by
  have h := (ha.const_mul a).eventually (lt_mem_nhds (mul_self_pos.mpr hn))
  filter_upwards [hr,h] with t hrt hsign
  have h' : 0 < (a * e t 0) * (r t)⁻¹ := by
    simpa only [mul_left_comm, mul_assoc, mul_comm] using hsign
  exact pos_of_mul_pos_left h' (inv_pos.mpr hrt).le

/-- Lemma 2.44 (lem:minimal-graph). First divide by ε,
then use its fixed sign to divide by |ε|. Lemma 2.42 applied with this
positive scale forces the computed limit to vanish. -/
theorem signed_ratio (ht : IsTimeFilter J 𝓓) (hn : NoLimitingDirection 𝓓 J w)
    {r : ℝ → ℝ} {a : ℝ} {v c : Point n} (hne : a ≠ 0)
    (hr : ∀ᶠ t in along ht, 0 < r t)
    (ha : Tendsto (fun t ↦ (r t)⁻¹ * e t 0) (along ht) (𝓝 a))
    (hv : Tendsto (fun t ↦ (r t)⁻¹ • (w t + Δ t)) (along ht) (𝓝 v))
    (hc : Tendsto (fun t ↦ (e t 0)⁻¹ • Δ t) (along ht) (𝓝 c)) :
    a⁻¹ • v = c ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ t in along ht, ‖w t‖ < ε * |e t 0| := by
  have he := signed_component ht hne hr ha
  have hsum : Tendsto (fun t ↦ (e t 0)⁻¹ • (w t + Δ t)) (along ht) (𝓝 (a⁻¹ • v)) := by
    apply ((ha.inv₀ hne).smul hv).congr'
    filter_upwards [hr] with t hrt
    change ((r t)⁻¹ * e t 0)⁻¹ • (r t)⁻¹ • _ = _
    rw [← mul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (inv_ne_zero hrt.ne'), mul_one]
  have hw : Tendsto (fun t ↦ (e t 0)⁻¹ • w t) (along ht) (𝓝 (a⁻¹ • v - c)) := by
    simpa only [smul_add,add_sub_cancel_right] using hsum.sub hc
  have habs : Tendsto (fun t ↦ |e t 0|⁻¹ • w t) (along ht)
      (𝓝 (Real.sign a • (a⁻¹ • v - c))) := by
    apply (hw.const_smul (Real.sign a)).congr'
    filter_upwards [he] with t hsign
    rcases mul_pos_iff.mp hsign with ⟨hp,hp'⟩ | ⟨hn,hn'⟩
    · simp [Real.sign_of_pos hp,abs_of_pos hp']
    · simp [Real.sign_of_neg hn,abs_of_neg hn']
  have hpos : ∀ᶠ t in along ht, 0 < |e t 0| := he.mono fun _ h ↦
    abs_pos.mpr (right_ne_zero_of_mul h.ne')
  have hz := must_zero ht hn hpos habs
  have hsign : Real.sign a ≠ 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · simp [Real.sign_of_neg h]
    · simp [Real.sign_of_pos h]
  have heq := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hsign)
  refine ⟨heq,?_⟩
  rw [hz] at habs
  have hnorm := habs.norm
  rw [norm_zero] at hnorm
  intro ε hε
  filter_upwards [hpos,hnorm.eventually (gt_mem_nhds hε)] with t ht' hlt
  change ‖|e t 0|⁻¹ • w t‖ < ε at hlt
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht'.le),
    inv_mul_lt_iff₀ ht', mul_comm] at hlt
  exact hlt

#print axioms lift_difference
#print axioms signed_component
#print axioms signed_ratio
end SliceLimit

end DefinableGradient
