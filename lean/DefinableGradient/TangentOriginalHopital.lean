module

public import DefinableGradient.TangentOriginalIncrement

/-! # Vector-valued l’Hôpital rules for the two chart ends -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.Observations.Tangent
open Time Formula Minimum OMinimal

variable {J : Set ℝ} {n : ℕ} {x : ℝ → Point n} {h : ℝ → ℝ} {e : Point n} {l : ℝ}

/-- Corollary 8.7 (nri:unit-tangent), eq:obs-ratio. Vector-valued
l’Hôpital rule for a vanishing numerator and denominator. In the
derivative-ratio estimate pass to the limit in the upper endpoint. -/
theorem lhopital_zero (ho : IsOpen J) (hc : Convex ℝ J)
    (hx : ContDiffOn ℝ 1 x J) (hh : ContDiffOn ℝ 1 h J) (hl : l ∈ J)
    (hp : ∀ t ∈ J ∩ Ioi l, 0 < deriv h t)
    (ht : EndZero J (fun r ↦ ‖(deriv h r)⁻¹ • deriv x r - e‖))
    (hx0 : Tendsto x (endFilter J) (𝓝 0)) (hh0 : Tendsto h (endFilter J) (𝓝 0))
    (hn : ∀ s ∈ J ∩ Ioi l, h s < 0) :
    EndZero J (fun r ↦ ‖(h r)⁻¹ • x r - e‖) := by
  let : Nonempty J := ⟨⟨l,hl⟩⟩
  have : (endFilter J).NeBot := by unfold endFilter; infer_instance
  intro δ hδ
  obtain ⟨b,hb,hinc⟩ := ratio_increment ho hc hx hh hl hp ht (half_pos hδ)
  refine ⟨b,hb.1,?_⟩
  intro s hs
  have hs' := hn _ ⟨hs.1,lt_trans hb.2 hs.2⟩
  have ht' := ((hx0.sub (hh0.smul_const e)).sub_const (x s - h s • e)).norm
  have he := tendsto_const_nhds (x := δ/2) |>.mul (hh0.sub_const (h s))
  have hle := le_of_tendsto_of_tendsto ht' he ((tail ho hs.1).mono (hinc s hs))
  simp only [zero_smul, sub_self, zero_sub, norm_neg] at hle
  change ‖(h s)⁻¹ • x s - e‖ < δ
  rw [ratio_norm _ _ _ hs'.ne,abs_of_neg hs']
  exact lt_of_le_of_lt ((div_le_iff₀ (neg_pos.mpr hs')).mpr hle) (half_lt_self hδ)

#print axioms lhopital_zero

/-- Corollary 8.7 (nri:unit-tangent), eq:obs-ratio. Vector-valued
l’Hôpital rule for a denominator tending to positive infinity. Divide
the derivative-ratio estimate by h(t), with the lower endpoint fixed. -/
theorem lhopital_top (ho : IsOpen J) (hc : Convex ℝ J)
    (hx : ContDiffOn ℝ 1 x J) (hh : ContDiffOn ℝ 1 h J) (hl : l ∈ J)
    (hp : ∀ t ∈ J ∩ Ioi l, 0 < deriv h t)
    (ht : EndZero J (fun r ↦ ‖(deriv h r)⁻¹ • deriv x r - e‖))
    (hh' : Tendsto h (endFilter J) atTop) :
    EndZero J (fun r ↦ ‖(h r)⁻¹ • x r - e‖) := by
  intro δ hδ
  obtain ⟨b,hb,hinc⟩ := ratio_increment ho hc hx hh hl hp ht (half_pos hδ)
  obtain ⟨s,hs,hbs⟩ := Clock.later ho hb.1
  have hδ' := half_pos hδ
  apply cutoff ⟨l,hl⟩
  filter_upwards [tail ho hs,hh'.eventually (eventually_gt_atTop 0),
    hh'.eventually (eventually_gt_atTop
      ((‖x s - h s • e‖ - δ / 2 * h s) / (δ / 2)))] with t ht hp' hb'
  have hi := hinc s ⟨hs,hbs⟩ t ht
  have hle := norm_le_norm_sub_add (x t - h t • e) (x s - h s • e)
  change ‖(h t)⁻¹ • x t - e‖ < δ
  rw [ratio_norm _ _ _ hp'.ne',abs_of_pos hp',div_lt_iff₀ hp']
  linarith [(div_lt_iff₀ hδ').mp hb']

#print axioms lhopital_top

end DefinableGradient.Observations.Tangent
