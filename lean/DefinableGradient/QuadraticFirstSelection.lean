module

public import DefinableGradient.QuadraticRescaling

/-! # Derivatives of the minimizing selector after its first rescaling -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Barrier
open OMinimal Formula Minimum

/-- Lemma 2.55 (nri:s2:quadratic), the product rule for u(s)=s v(s)
gives the small vertical derivative when v and s v' both tend to zero. -/
theorem vertical_product {k : ℕ+} {u v : ℝ → Point k} {b : ℝ} (hb : 0 < b)
    (he : ∀ s ∈ Ioo 0 b, u s = s • v s) (hc : ContDiffOn ℝ 1 v (Ioo 0 b))
    (h0 : Tendsto v (𝓝[>] 0) (𝓝 0))
    (hd : Tendsto (fun s : ℝ ↦ s * ‖deriv v s‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s ↦ ‖deriv u s‖) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun s : ℝ ↦ s • deriv v s) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply hd.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < s from hs)]
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  apply (show Tendsto (fun s : ℝ ↦ s • deriv v s + v s) (𝓝[>] 0) (𝓝 0) by
    simpa only [add_zero] using hlim.add h0).congr'
  filter_upwards [Ioo_mem_nhdsGT hb] with s hs
  have hv := (hc.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt one_ne_zero
  have hder := ((hasDerivAt_id' s).smul hv.hasDerivAt).congr_of_eventuallyEq
    (show u =ᶠ[𝓝 s] fun t ↦ t • v t by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using he t ht)
  simpa only [one_smul] using hder.deriv.symm

/-- Lemma 2.55 (nri:s2:quadratic), nri:s2:scaled-selection and
nri:s2:small-selection. Apply 2.53 to u/s and restore its factor s. -/
theorem first_selection {S : OMinimal} {m : ℕ} {k : ℕ+} {W : Set (Point m)}
    {F : Set (Point (m + 1))} (hW : IsOpen W) (hw : S.DefSet W) (hF : S.DefSet F)
    (hFW : ∀ z ∈ F, fstCoord m 1 z ∈ W ∧ 0 < last m 1 z 0)
    {u : Point (m + 1) → Point k} (hu : S.DefMap F u)
    (hstrip : ∀ x ∈ W, ∃ b > (0 : ℝ), ∀ s ∈ Ioo 0 b, concatenate x (singletonCoord s) ∈ F)
    (hlim : ∀ x ∈ W, Tendsto (fun s : ℝ ↦ s⁻¹ * ‖u (concatenate x (singletonCoord s))‖)
      (𝓝[>] 0) (𝓝 0)) :
    ∃ A ⊆ W, IsOpen A ∧ S.DefSet A ∧ ∃ O ⊆ F, IsOpen O ∧ S.DefSet O ∧
      dimension (W \ A) < (m : EReal) ∧ ContDiffOn ℝ 1 u O ∧
      ∀ x ∈ A, ∃ b > (0 : ℝ), (∀ s ∈ Ioo 0 b, concatenate x (singletonCoord s) ∈ O) ∧
        Tendsto (fun s ↦ ‖deriv (fun t ↦ u (concatenate x (singletonCoord t))) s‖)
          (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun s : ℝ ↦ s⁻¹ *
          ‖fderiv ℝ (fun y ↦ u (concatenate y (singletonCoord s))) x‖) (𝓝[>] 0) (𝓝 0) := by
  let v (z : Point (m + 1)) := (last m 1 z 0)⁻¹ • u z
  have hv : S.DefMap F v := divide_def (Nat.succ_pos _) k.pos hu
    (second m 1 0) (fun z hz ↦ (hFW z hz).2.ne')
  have hz (x) (hx : x ∈ W) :
      Tendsto (fun s ↦ v (concatenate x (singletonCoord s))) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (hlim x hx).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [v,last_concat]
    change _ = ‖s⁻¹ • u (concatenate x (singletonCoord s))‖
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (show 0 < s from hs).le)]
  obtain ⟨A,hA,hAo,hdA,O,hO,hOo,hdO,hexc,hvO,hxy⟩ :=
    differentiate_zero hW hw hF hFW hv hstrip hz
  have huO := unscaled_regular hvO (fun z hz ↦ (hFW z (hO hz)).2)
  refine ⟨A,hA,hAo,hdA,O,hO,hOo,hdO,hexc,huO,?_⟩
  intro x hx
  obtain ⟨b,hb,hstrip',h⟩ := hxy x hx
  obtain ⟨hbase,hvert⟩ := split_derivative_limit
    (Eventually.of_forall fun s ↦ norm_nonneg _) (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_nonneg (show 0 < s from hs).le (norm_nonneg _)) h
  refine ⟨b,hb,hstrip',vertical_product hb ?_ ?_ (hz x (hA hx)) hvert,?_⟩
  · intro s hs
    simpa only [v,last_concat,singletonCoord,WithLp.ofLp_toLp] using
      (smul_inv_smul₀ hs.1.ne' (u (concatenate x (singletonCoord s)))).symm
  · exact hvO.comp (Unary.vertical_smooth x).contDiffOn hstrip'
  · refine hbase.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa only [v,last_concat,singletonCoord,WithLp.ofLp_toLp] using base_norm_divide
      (fun y ↦ u (concatenate y (singletonCoord s))) s (show 0 < s from hs).le x

#print axioms vertical_product
#print axioms first_selection
end DefinableGradient.Barrier
