module

public import DefinableGradient.TransferError
public import DefinableGradient.SliceLimit

/-! # The discrepancy of the normal block and the two transfer estimates -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Time Matrix
variable {k : ℕ+} {J D : Set ℝ} {𝓓 : Set (Set ℝ)} {L : ℝ → Mat k} {A : Mat k} {H : ℝ}

/-- Lemma 2.47 (nri:s2:chart), the action of L is at most the action
of A plus the operator-norm discrepancy times the length of the argument. -/
theorem action_discrepancy (M A : Mat k) (v : Point k) :
    ‖chartAction M v‖ ≤ ‖chartAction A v‖ + ‖M - A‖ * ‖v‖ := by
  have hh := chart_action_bound (M - A) v
  change ‖chartAction (M - A) v‖ ≤ _ at hh
  rw [map_sub] at hh
  calc
    _ ≤ ‖chartAction A v‖ + ‖chartAction A v - chartAction M v‖ :=
      norm_le_norm_add_norm_sub _ _
    _ = ‖chartAction A v‖ + ‖chartAction M v - chartAction A v‖ := by rw [norm_sub_rev]
    _ ≤ _ := add_le_add le_rfl hh

/-- Lemma 2.47 (nri:s2:chart), pass the explicit estimate involving
Δ‖v‖ to the filter limit for every fixed vector, then rule out a kernel. -/
theorem normal_limit_det (ht : IsTimeFilter J 𝓓) (hD : D ∈ 𝓓)
    (h : HasLimit 𝓓 D L A)
    (hl : ∀ t ∈ D, ∀ v, ‖v‖ ≤ 2 * H ^ 2 * ‖chartAction (L t) v‖) :
    (∀ v, ‖v‖ ≤ 2 * H ^ 2 * ‖chartAction A v‖) ∧ A.det ≠ 0 := by
  have hn : (SliceLimit.along ht).NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have he : (∅ : Set ℝ) ∈ SliceLimit.along ht := by rw [hbot]; simp
    exact ht.proper (by simpa using (show J ∩ ∅ ∈ 𝓓 from he))
  have hΔ : Tendsto (fun t ↦ ‖L t - A‖) (SliceLimit.along ht) (𝓝 0) := by
    simpa using ((SliceLimit.limit ht h).sub (tendsto_const_nhds (x := A))).norm
  have hlow (v : Point k) : ‖v‖ ≤ 2 * H ^ 2 * ‖chartAction A v‖ := by
    have htend : Tendsto (fun t ↦ 2 * H ^ 2 * (‖chartAction A v‖ + ‖L t - A‖ * ‖v‖))
        (SliceLimit.along ht) (𝓝 (2 * H ^ 2 * ‖chartAction A v‖)) := by
      simpa using tendsto_const_nhds.mul ((tendsto_const_nhds (x := ‖chartAction A v‖)).add
        (hΔ.mul (tendsto_const_nhds (x := ‖v‖))))
    apply ge_of_tendsto htend
    filter_upwards [SliceLimit.late ht hD] with t ht
    exact (hl t ht v).trans (mul_le_mul_of_nonneg_left (action_discrepancy _ _ _) (by positivity))
  refine ⟨hlow,?_⟩
  intro hdet
  obtain ⟨v,hv,hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let y : Point k := toLp 2 v
  have hy : chartAction A y = 0 := ofLp_injective _ hv0
  have hz := hlow y
  rw [hy,norm_zero,mul_zero] at hz
  exact hv (congrArg ofLp (norm_le_zero_iff.mp hz))

/-- Lemma 2.47 (eq:chart:relative), before any restriction to a
prescribed accuracy, the projected quadratic error gives this inequality
at every visit. -/
theorem normal_relative_bound (M A : Mat k) (w n : Point k) (δ H : ℝ)
    (hq : ‖n - chartAction M w‖ ≤ 16 * H ^ 4 * δ⁻¹ * ‖w‖ ^ 2) :
    ‖n - chartAction A w‖ ≤ (‖M - A‖ + 16 * H ^ 4 * δ⁻¹ * ‖w‖) * ‖w‖ := by
  have hh := chart_action_bound (M - A) w
  change ‖chartAction (M - A) w‖ ≤ _ at hh
  rw [map_sub] at hh
  exact (norm_sub_le_norm_sub_add_norm_sub _ (chartAction M w) _).trans
    ((add_le_add hq hh).trans_eq (by ring))

/-- Lemma 2.47 (eq:chart:small). Both terms of the relative factor are
small on a common filter member. Zero residuals are allowed. -/
theorem normal_relative_small (ht : IsTimeFilter J 𝓓) {G : Set ℝ} (hD : D ∈ 𝓓)
    {w n : ℝ → Point k} {δ : ℝ → ℝ} (hH : 1 ≤ H) (hd : ∀ t ∈ D, 0 < δ t)
    (hs : ∀ r : ℝ, 0 < r → {t ∈ J | ‖w t‖ < r * δ t} ∈ 𝓓) (hL : HasLimit 𝓓 G L A)
    (he : ∀ t ∈ D, ‖n t - chartAction A (w t)‖ ≤
      (‖L t - A‖ + 16 * H ^ 4 * (δ t)⁻¹ * ‖w t‖) * ‖w t‖) :
    ∀ ε : ℝ, 0 < ε → {t ∈ J | ‖n t - chartAction A (w t)‖ ≤ ε * ‖w t‖} ∈ 𝓓 := by
  intro ε hε
  have hp := zero_lt_one.trans_le hH
  refine ht.upward (ht.inter hD (ht.inter (hL _ (half_pos hε)) (hs (ε / (32 * H^4))
    (by positivity)))) ?_ (fun _ h ↦ h.1)
  rintro t ⟨htD,⟨_,hM⟩,htJ,hw⟩
  have hδ := hd t htD
  have herr : 16 * H ^ 4 * (δ t)⁻¹ * ‖w t‖ ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left hw.le (by positivity)).trans_eq ?_
    field_simp
    ring
  exact ⟨htJ,(he t htD).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩

#print axioms action_discrepancy
#print axioms normal_limit_det
#print axioms normal_relative_bound
#print axioms normal_relative_small
end DefinableGradient.NormalChart
