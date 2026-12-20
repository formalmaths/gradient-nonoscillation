module

public import DefinableGradient.TangentOriginalIncrement

/-! # The scalar projection along the limiting unit vector -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.Observations.Tangent
open Time Formula Minimum OMinimal

variable {n : ℕ} {e : Point n}

/-- Corollary 8.7 (nri:unit-tangent), eq:obs-projection.
Cauchy–Schwarz controls the discrepancy of the scalar projection from
one, and division by that projection costs at most a factor two. -/
theorem projection_bound (he : ‖e‖ = 1) {v w : Point n} (hv : v ≠ 0)
    (hw : w = ‖v‖⁻¹ • v) (hclose : ‖w - e‖ < 1 / 2) :
    ⟪e,v⟫ = ‖v‖ * ⟪e,w⟫ ∧ ‖v‖ / 2 ≤ ⟪e,v⟫ ∧
    ‖⟪e,v⟫⁻¹ • v - e‖ ≤ 4 * ‖w - e‖ := by
  have hp := norm_pos_iff.mpr hv
  have hmul : ‖v‖ • w = v := by rw [hw,smul_inv_smul₀ hp.ne']
  have hinner : ⟪e,v⟫ = ‖v‖ * ⟪e,w⟫ := by rw [← real_inner_smul_right,hmul]
  have hsub := abs_real_inner_le_norm e (w - e)
  rw [inner_sub_right,real_inner_self_eq_norm_sq,he,one_pow,one_mul] at hsub
  have hhalf : 1 / 2 ≤ ⟪e,w⟫ := by linarith [(abs_le.mp hsub).1]
  have hi : 0 < ⟪e,w⟫ := by linarith
  refine ⟨hinner,?_,?_⟩
  · rw [hinner,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hhalf hp.le
  have hdir : ⟪e,v⟫⁻¹ • v = ⟪e,w⟫⁻¹ • w := by
    rw [hinner,mul_inv_rev,mul_smul,← hw]
  rw [hdir,ratio_norm _ _ _ hi.ne',abs_of_pos hi,div_le_iff₀ hi]
  have hdist : ‖e - ⟪e,w⟫ • e‖ ≤ ‖w - e‖ := by
    rw [show e - ⟪e,w⟫ • e = (1 - ⟪e,w⟫) • e by rw [sub_smul, one_smul],
      norm_smul,Real.norm_eq_abs,he,
      mul_one,abs_sub_comm]
    exact hsub
  exact (norm_sub_le_norm_sub_add_norm_sub w e _).trans
    (by nlinarith [norm_nonneg (w - e)])

#print axioms projection_bound

variable {J : Set ℝ} {x w : ℝ → Point n} {a : ℝ}

/-- Corollary 8.7 (nri:unit-tangent), eq:obs-projection and
eq:obs-displacement. Differentiate h, select the tail with projection
at least one half, pass to the derivative ratio and integrate. -/
theorem projection (ho : IsOpen J) (hc : Convex ℝ J) (hx : ContDiffOn ℝ 1 x J)
    (ha : a ∈ J) (he : ‖e‖ = 1)
    (hw : ∀ r ∈ J ∩ Ioi a, deriv x r ≠ 0 ∧ w r = ‖deriv x r‖⁻¹ • deriv x r)
    (hlim : EndZero J (fun r ↦ ‖w r - e‖)) (q : Point n) :
    let h := fun r ↦ ⟪e,x r - q⟫
    ContDiffOn ℝ 1 h J ∧ ∃ l ∈ J ∩ Ioi a,
      (∀ r ∈ J ∩ Ioi l, deriv h r = ‖deriv x r‖ * ⟪e,w r⟫ ∧
        ‖deriv x r‖ / 2 ≤ deriv h r ∧ 0 < deriv h r ∧
        ‖(deriv h r)⁻¹ • deriv x r - e‖ ≤ 4 * ‖w r - e‖) ∧
      EndZero J (fun r ↦ ‖(deriv h r)⁻¹ • deriv x r - e‖) ∧
      ∀ s ∈ J ∩ Ioi l, ∀ t ∈ J ∩ Ioi l, s < t →
        h s < h t ∧ ‖x t - x s‖ ≤ 2 * (h t - h s) := by
  intro h
  have hh : ContDiffOn ℝ 1 h J := ContDiffOn.inner ℝ contDiffOn_const
    (hx.sub contDiffOn_const)
  obtain ⟨b,hb,hs⟩ := hlim (1/2) (by norm_num)
  obtain ⟨l,hl,hal,hbl⟩ := later ho ha hb
  have hproj (r) (hr : r ∈ J ∩ Ioi l) : deriv h r = ‖deriv x r‖ * ⟪e,w r⟫ ∧
      ‖deriv x r‖ / 2 ≤ deriv h r ∧ 0 < deriv h r ∧
      ‖(deriv h r)⁻¹ • deriv x r - e‖ ≤ 4 * ‖w r - e‖ := by
    have hd := ((hx.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hr.1)).hasDerivAt
    have hd' : HasDerivAt h ⟪e,deriv x r⟫ r := by
      simpa only [inner_zero_left,add_zero] using
        (HasDerivAt.inner ℝ (hasDerivAt_const r e) (hd.sub_const q))
    obtain ⟨hn,hw'⟩ := hw _ ⟨hr.1,hal.trans hr.2⟩
    obtain ⟨hf,hl',hb'⟩ := projection_bound he hn hw' (hs _ ⟨hr.1,hbl.trans hr.2⟩)
    rw [hd'.deriv]
    exact ⟨hf,hl',(half_pos (norm_pos_iff.mpr hn)).trans_le hl',hb'⟩
  refine ⟨hh,l,⟨hl,hal⟩,hproj,?_,?_⟩
  · intro δ hδ
    obtain ⟨u,hu,hu'⟩ := hlim (δ/4) (by positivity)
    obtain ⟨t,ht,hlt,hut⟩ := later ho hl hu
    refine ⟨t,ht,fun r hr ↦ (hproj r ⟨hr.1,hlt.trans hr.2⟩).2.2.2.trans_lt ?_⟩
    linarith [show ‖w r - e‖ < δ / 4 from hu' r ⟨hr.1,hut.trans hr.2⟩]
  intro s hs t ht hst
  have hm := strictMonoOn_of_deriv_pos (hc.inter (convex_Ioi l))
    (hh.continuousOn.mono inter_subset_left)
    (fun _ hr ↦ (hproj _ (interior_subset hr)).2.2.1)
  refine ⟨hm hs ht hst,displacement ho hc hx hh hs.1 ht.1 hst ?_⟩
  intro r hr
  have hrl := (convex_iff_ordConnected.mp (hc.inter (convex_Ioi l))).out hs ht hr
  linarith [(hproj _ hrl).2.1]

#print axioms projection

end DefinableGradient.Observations.Tangent
