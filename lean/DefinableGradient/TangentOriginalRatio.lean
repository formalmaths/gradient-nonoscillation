module

public import DefinableGradient.TangentOriginalHopital
public import DefinableGradient.TangentOriginalProjection

/-! # The projected ratio in the finite and infinite charts -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.Observations.Tangent
open Time Formula Minimum OMinimal

variable {J : Set ℝ} {n : ℕ} {x : ℝ → Point n} {l : ℝ}

/-- Corollary 8.7 (nri:unit-tangent), eq:obs-ratio, infinite chart.
The reciprocal distance tends to zero and is eventually positive by
admissibility. Use the reverse triangle inequality for every fixed s. -/
theorem escapes (ho : IsOpen J) {p : Point n} {T : ℝ} (hT : T ∈ J)
    (ha : ∀ r ∈ J ∩ Ioi T, x r - p ∈ chartDomain n (-1))
    (h : EndZero J (fun r ↦ ‖x r - p‖ ^ (-1 : ℝ))) (s : ℝ) :
    Tendsto (fun r ↦ ‖x r - x s‖) (endFilter J) atTop := by
  have hlim : Tendsto (fun r ↦ ‖x r - p‖) (endFilter J) atTop := by
    have h0 : Tendsto (fun r ↦ ‖x r - p‖⁻¹) (endFilter J) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · apply (converges ho ⟨T,hT⟩).mp
        intro δ hδ
        obtain ⟨a,ha,hh⟩ := h δ hδ
        refine ⟨a,ha,fun r hr ↦ ?_⟩
        simpa [Real.rpow_neg_one] using hh r hr
      filter_upwards [tail ho hT] with r hr
      have hn := (ha r hr).resolve_left (by norm_num)
      exact inv_pos.mpr (norm_pos_iff.mpr hn)
    simpa only [Function.comp_def,inv_inv] using tendsto_inv_nhdsGT_zero.comp h0
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [hlim.eventually (eventually_ge_atTop (b + ‖x s - p‖))] with r hr
  have he := norm_sub_le_norm_sub_add_norm_sub (x r) (x s) p
  exact le_of_add_le_add_right (hr.trans he)

#print axioms escapes

/-- Corollary 8.7 (nri:unit-tangent), eq:obs-ratio. In the finite
chart h increases to zero from below. In the infinite chart the
displacement estimate forces h to diverge. Apply the corresponding
l’Hôpital rule in each case. -/
theorem ratio (ho : IsOpen J) (hc : Convex ℝ J) (hx : ContDiffOn ℝ 1 x J)
    {p q e : Point n} {v T : ℝ} (hv : IsSign v) (hT : T ∈ J)
    (ha : ∀ r ∈ J ∩ Ioi T, x r - p ∈ chartDomain n v)
    (hlim : EndZero J (fun r ↦ ‖x r - p‖ ^ v))
    (hq : v = -1 ∨ q = p) (hl : l ∈ J) :
    let h := fun r ↦ ⟪e,x r - q⟫
    ContDiffOn ℝ 1 h J →
    (∀ r ∈ J ∩ Ioi l, 0 < deriv h r) →
    EndZero J (fun r ↦ ‖(deriv h r)⁻¹ • deriv x r - e‖) →
    (∀ s ∈ J ∩ Ioi l, ∀ t ∈ J ∩ Ioi l, s < t →
      h s < h t ∧ ‖x t - x s‖ ≤ 2 * (h t - h s)) →
    ∃ m ∈ J ∩ Ioi l, sSup ((fun r ↦ v * h r) '' (J ∩ Ioi m)) ≤ 0 ∧
      0 ∉ h '' (J ∩ Ioi m) ∧ (∀ r ∈ J ∩ Ioi m, 0 < -v * h r) ∧
      EndZero J (fun r ↦ ‖(h r)⁻¹ • (x r - q) - e‖) := by
  intro h hh hd ht hdisp
  let y := fun r ↦ x r - q
  have hy : ContDiffOn ℝ 1 y J := hx.sub contDiffOn_const
  have ht' : EndZero J (fun r ↦ ‖(deriv h r)⁻¹ • deriv y r - e‖) := by
    intro δ hδ
    obtain ⟨a,ha,hs⟩ := ht δ hδ
    refine ⟨a,ha,fun r hr ↦ ?_⟩
    have he : deriv y r = deriv x r :=
      (((hx.differentiableOn one_ne_zero).differentiableAt
        (ho.mem_nhds hr.1)).hasDerivAt.sub_const q).deriv
    simpa only [he] using hs r hr
  have hcase : ∃ m ∈ J ∩ Ioi l, (∀ r ∈ J ∩ Ioi m, 0 < -v * h r) ∧
      EndZero J (fun r ↦ ‖(h r)⁻¹ • y r - e‖) := by
    obtain ⟨s,hs,hls⟩ := Clock.later ho hl
    rcases (show v = 1 ∨ v = -1 from Or.symm hv) with rfl|rfl
    · have hq' : q = p := hq.resolve_left (by norm_num)
      have hy0 : Tendsto y (endFilter J) (𝓝 0) := by
        apply (converges ho ⟨l,hl⟩).mp
        simpa only [y,hq',sub_zero,Real.rpow_one] using hlim
      have hh0 : Tendsto h (endFilter J) (𝓝 0) := by
        have h' := (tendsto_const_nhds (x := e)).inner (𝕜 := ℝ) hy0
        rwa [inner_zero_right] at h'
      let : Nonempty J := ⟨⟨l,hl⟩⟩
      have : (endFilter J).NeBot := by unfold endFilter; infer_instance
      have hn (r) (hr : r ∈ J ∩ Ioi l) : h r < 0 := by
        obtain ⟨u,hu,hru⟩ := Clock.later ho hr.1
        have hu' : u ∈ J ∩ Ioi l := ⟨hu,lt_trans hr.2 hru⟩
        apply (hdisp r hr u hu' hru).1.trans_le
        apply ge_of_tendsto hh0
        filter_upwards [tail ho hu] with t ht
        exact (hdisp _ hu' _ ⟨ht.1,lt_trans hu'.2 ht.2⟩ ht.2).1.le
      refine ⟨s,⟨hs,hls⟩,fun r hr ↦ ?_,lhopital_zero ho hc hy hh hl hd ht' hy0 hh0 hn⟩
      simpa only [neg_one_mul,neg_pos] using hn r ⟨hr.1,hls.trans hr.2⟩
    have hfar (u) (_ : u ∈ J ∩ Ioi l) := escapes ho hT ha hlim u
    have hh' : Tendsto h (endFilter J) atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [tail ho hs,(hfar s ⟨hs,hls⟩).eventually
        (eventually_ge_atTop (2 * (b - h s)))] with t ht hfar'
      have hle := (hdisp s ⟨hs,hls⟩ t ⟨ht.1,hls.trans ht.2⟩ ht.2).2
      linarith [show 2 * (b - h s) ≤ ‖x t - x s‖ from hfar']
    obtain ⟨a,ha,hpos⟩ := cutoff ⟨l,hl⟩ (hh'.eventually (eventually_gt_atTop 0))
    obtain ⟨m,hm,hlm,ham⟩ := later ho hl ha
    refine ⟨m,⟨hm,hlm⟩,fun r hr ↦ ?_,lhopital_top ho hc hy hh hl hd ht' hh'⟩
    simpa only [neg_neg,one_mul] using hpos r ⟨hr.1,ham.trans hr.2⟩
  obtain ⟨m,hm,hpos,hend⟩ := hcase
  refine ⟨m,hm,?_,?_,hpos,hend⟩
  · obtain ⟨r,hr,hmr⟩ := Clock.later ho hm.1
    refine csSup_le (Nonempty.image _ ⟨r,hr,hmr⟩) ?_
    rintro _ ⟨r,hr,rfl⟩
    exact (neg_pos.mp (by rw [← neg_mul]; exact hpos r hr)).le
  rintro ⟨r,hr,he⟩
  have h := hpos r hr
  rw [he,mul_zero] at h
  exact lt_irrefl _ h

#print axioms ratio

end DefinableGradient.Observations.Tangent
