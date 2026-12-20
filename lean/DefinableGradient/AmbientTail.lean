module

public import DefinableGradient.EuclideanEnd

/-!
# The oriented tail in the ambient incidence theorem

Theorem 1.3 (nri:unified). Work directly on the oriented
interior tails so that the proof applies to finite and infinite ends alike.
-/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient

/-- Theorem 1.3 (nri:unified), membership in the chart and the norm identity
on the oriented tail. -/
theorem ambient_tail_chart {n : ℕ+} {I : Set ℝ} {T z v : ℝ} {p : Point n}
    {θ : ℝ → Point n} {ι : Point n → Point n} (hz : IsSign z) (hv : IsSign v)
    (hc : ι p = 0) (hi : ∀ x, x ≠ p → ι x = ‖x - p‖ ^ (v - 1) • (x - p))
    (hn : ∀ t ∈ interior I, 0 ≤ z * (t - T) → -v - 1 < ‖θ t - p‖) :
    ∀ r ∈ OrientedTail (interior I) z T, (v = 1 ∨ θ (z * r) - p ≠ 0) ∧
      ‖ι (θ (z * r))‖ = ‖θ (z * r) - p‖ ^ v := by
  rintro _ ⟨⟨t, ht, rfl⟩, hT⟩
  change z * T < z * t at hT
  have hzt : z * (z * t) = t := by rcases hz with rfl | rfl <;> simp
  rw [hzt]
  have he (x : Point n) : ι x = euclideanChart p v x := by
    by_cases hx : x = p
    · rw [hx, hc, euclideanChart_center]
    · rw [hi _ hx, euclideanChart_off _ hx]
  rw [he]
  rcases hv with rfl | rfl
  · have hp := hn t ht (by rw [mul_sub]; exact sub_nonneg.mpr hT.le)
    rw [neg_neg, sub_self] at hp
    have hne := norm_pos_iff.mp hp
    refine ⟨Or.inr hne, ?_⟩
    rw [euclideanChart_inv_norm (sub_ne_zero.mp hne), Real.rpow_neg (norm_nonneg _),
      Real.rpow_one]
  · exact ⟨Or.inl rfl, by rw [euclideanChart_one, Real.rpow_one]⟩

/-- Theorem 1.3 (nri:unified), the chart condition and zero lower limit
required for the one-end application of Proposition 7.3. -/
theorem ambient_tail {n : ℕ+} {I : Set ℝ} {T z v : ℝ} {p : Point n}
    {θ : ℝ → Point n} {ι : Point n → Point n} (hz : IsSign z) (hv : IsSign v)
    (hc : ι p = 0) (hi : ∀ x, x ≠ p → ι x = ‖x - p‖ ^ (v - 1) • (x - p))
    (hl : LowerLimitZero I z (fun t ↦ ‖ι (θ t)‖))
    (hn : ∀ t ∈ interior I, 0 ≤ z * (t - T) → -v - 1 < ‖θ t - p‖) :
    (∀ r ∈ OrientedTail (interior I) z T, v = 1 ∨ θ (z * r) - p ≠ 0) ∧
      LowerLimitZero (OrientedTail (interior I) z T) 1 (fun r ↦ ‖θ (z * r) - p‖ ^ v) := by
  have chart := ambient_tail_chart hz hv hc hi hn
  refine ⟨fun r hr ↦ (chart r hr).1, ?_⟩
  have hzz (t : ℝ) : z * (z * t) = t := by rcases hz with rfl | rfl <;> simp
  have him : (fun t ↦ z * t) '' interior I = (fun t ↦ z * t) ⁻¹' interior I := by
    ext r
    constructor
    · rintro ⟨t, ht, rfl⟩
      change z * (z * t) ∈ interior I
      rwa [hzz]
    · exact fun hr ↦ ⟨z * r, hr, hzz r⟩
  have ho : IsOpen (OrientedTail (interior I) z T) := by
    unfold OrientedTail
    rw [him]
    exact (isOpen_interior.preimage (continuous_const.mul continuous_id)).inter isOpen_Ioi
  unfold LowerLimitZero
  rw [ho.interior_eq]
  rintro δ hδ _ ⟨⟨s, hs, rfl⟩, hT⟩
  obtain ⟨t, ht, hst, hδt⟩ := hl δ hδ s hs
  rw [mul_sub] at hst
  have hlt : z * s < z * t := sub_pos.mp hst
  have ht' : z * t ∈ OrientedTail (interior I) z T :=
    ⟨mem_image_of_mem _ ht, lt_trans hT hlt⟩
  refine ⟨z * t, ht', by rwa [one_mul], ?_⟩
  change ‖θ (z * (z * t)) - p‖ ^ v < δ
  rw [← (chart _ ht').2, hzz]
  exact hδt

#print axioms ambient_tail_chart
#print axioms ambient_tail

end DefinableGradient

