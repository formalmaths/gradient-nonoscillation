module

public import DefinableGradient.QuadraticChainMean

/-! # The radial chain rule and the quadratic selector limit -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace DefinableGradient.Barrier
open NormalChart InnerProductSpace
variable {m k : ℕ} {G : Point (m + k) → ℝ}

/-- Lemma 2.55 (nri:s2:small-slope), the radial derivative of the composite
is the inner product of the vertical gradient with the selector derivative. -/
theorem radial_chain (b : Point m) (u : ℝ → Point k) {s : ℝ}
    (hu : DifferentiableAt ℝ u s) (hG : DifferentiableAt ℝ G (concatenate b (u s))) :
    HasDerivAt (fun t ↦ G (concatenate b (u t)))
      ⟪vertGrad G (concatenate b (u s)),deriv u s⟫ s := by
  let L := (unpack m k).symm.toContinuousLinearMap
  have hc : DifferentiableAt ℝ (fun y : Point k ↦ concatenate b y) (u s) :=
    (L.hasFDerivAt.comp _
      ((hasFDerivAt_const b (u s)).prodMk (hasFDerivAt_id (u s)))).differentiableAt
  have hv : DifferentiableAt ℝ (fun y : Point k ↦ G (concatenate b y)) (u s) := hG.comp _ hc
  rw [vertGrad_cat,inner_gradient_left]
  exact hv.hasFDerivAt.comp_hasDerivAt s hu.hasDerivAt

/-- Lemma 2.55 (nri:s2:small-slope), Cauchy–Schwarz and
‖p(b,u)‖ ≤ Cs give s⁻¹|∂ₛg| → 0 on the positive fiber. -/
theorem scaled_radial_slope (b : Point m) (u : ℝ → Point k) {C : ℝ}
    (hd : ∀ᶠ s in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ u s ∧
      DifferentiableAt ℝ G (concatenate b (u s)) ∧ ‖vertGrad G (concatenate b (u s))‖ ≤ C * s)
    (hu : Tendsto (fun s ↦ ‖deriv u s‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s : ℝ ↦ s⁻¹ * |deriv (fun t ↦ G (concatenate b (u t))) s|)
      (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun s ↦ C * ‖deriv u s‖) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hu
  apply squeeze_zero' _ _ hlim
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_nonneg (inv_nonneg.mpr (show 0 < s from hs).le) (abs_nonneg _)
  · filter_upwards [hd,self_mem_nhdsWithin] with s hh hs
    have hpos : 0 < s := hs
    rw [(radial_chain b u hh.1 hh.2.1).deriv]
    have hinner := norm_inner_le_norm (𝕜 := ℝ) (vertGrad G (concatenate b (u s))) (deriv u s)
    rw [Real.norm_eq_abs] at hinner
    calc
      _ ≤ s⁻¹ * ((C * s) * ‖deriv u s‖) := mul_le_mul_of_nonneg_left
        (hinner.trans (mul_le_mul_of_nonneg_right hh.2.2 (norm_nonneg _))) (inv_nonneg.mpr hpos.le)
      _ = _ := by field_simp

/-- Lemma 2.55 (nri:s2:quadratic), nri:s2:mean-slope, the fixed-base composite has value
o(s²). The extension at zero uses continuity of G and its given value at
(b,0). The mean slope on [0,s] uses the preceding radial estimate. -/
theorem radial_quadratic_limit (b : Point m) (u : ℝ → Point k) {C : ℝ}
    (hG : ContinuousAt G (concatenate b 0)) (hzero : G (concatenate b 0) = 0)
    (hscale : Tendsto (fun s : ℝ ↦ s⁻¹ * ‖u s‖) (𝓝[>] 0) (𝓝 0))
    (hu : Tendsto (fun s ↦ ‖deriv u s‖) (𝓝[>] 0) (𝓝 0))
    (hd : ∀ᶠ s in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ u s ∧
      DifferentiableAt ℝ G (concatenate b (u s)) ∧ ‖vertGrad G (concatenate b (u s))‖ ≤ C * s) :
    Tendsto (fun s : ℝ ↦ (s ^ 2)⁻¹ * |G (concatenate b (u s))|) (𝓝[>] 0) (𝓝 0) := by
  have hnorm : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h : Tendsto (fun s : ℝ ↦ s * (s⁻¹ * ‖u s‖)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero,id_eq] using (tendsto_id.mono_left nhdsWithin_le_nhds).mul hscale
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [← mul_assoc,mul_inv_cancel₀ (show 0 < s from hs).ne',one_mul]
  have hpoint : Continuous (fun y : Point k ↦ concatenate b y) :=
    (unpack m k).symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hg : Tendsto (fun s ↦ G (concatenate b (u s))) (𝓝[>] 0) (𝓝 0) := by
    have hh := hG.tendsto.comp (hpoint.continuousAt.tendsto.comp hnorm)
    rwa [hzero] at hh
  apply quadratic_limit_of_slope hg _ (scaled_radial_slope b u hd hu)
  filter_upwards [hd] with s hs
  exact (radial_chain b u hs.1 hs.2.1).differentiableAt.hasDerivAt

#print axioms radial_chain
#print axioms scaled_radial_slope
#print axioms radial_quadratic_limit
end DefinableGradient.Barrier
