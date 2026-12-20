module

public import DefinableGradient.DiskMetricRows

/-! # Change of the metric on one short chord -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored) {y : Point C.m} {z : Point C.k}

/-- Lemma 3.16 (lem:disk-metric, eq:disk:metric-change), apply
the annular inequality to P(y) and P(b), and part (ii) of Lemma 3.11
at y. The weight only increases when the radius is decreased to |y|. -/
theorem annulus (hy : y ∈ C.W) (hz : z ∈ C.D) (hw : ‖w C (y, z)‖ ≤ 1)
    (ha : C.a y ≤ (1 / 2) * ‖y‖) {H : ℝ} (hd : ‖fderiv ℝ C.P y‖ ≤ H) :
    ‖fderiv ℝ C.𝓜 y‖ + (C.a y)⁻¹ * ‖C.M (C.P (C.b (y,z))) - C.M (C.P y)‖ ≤
      C.L * (H + 1) * ‖y‖ ^ ((C.β : ℝ) - 1) := by
  have hx : (y,z) ∈ C.W ×ˢ C.D := ⟨hy,hz⟩
  have hu := C.baseW.1.1 hy
  have h₀ := C.width.2.1 y hu
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr (by rintro rfl; exact C.avoidsOrigin hu)
  have hl : ‖y‖ ≤ ‖C.P y‖ := by rw [C.position.2 y hu]; exact Fourth.norm_first _ _
  have hp := hn.trans_le hl
  have hβ : (C.β : ℝ) ≤ 1 := by exact_mod_cast C.flow.hβ.2
  have hχ := Real.rpow_le_rpow_of_nonpos hn hl (sub_nonpos.mpr hβ)
  have hL := C.flow.hL
  have he : C.a y • w C (y,z) = C.P (C.b (y,z)) - C.P y := by
    rw [chord_eq C hx,smul_inv_smul₀ h₀.ne']
  have hdist : ‖C.P y - C.P (C.b (y,z))‖ ≤ C.a y := by
    rw [norm_sub_rev,← he,norm_smul,Real.norm_of_nonneg h₀.le]
    exact mul_le_of_le_one_right h₀.le hw
  have hP := C.position.1 hu
  have hp' : ‖C.P y‖ < C.ε := by simpa only [Metric.mem_ball,dist_zero_right] using hP
  have hm := C.flow.annular ⟨_,hP⟩ ⟨_,C.position.1 (C.foot.2.1 hx)⟩
    (by rwa [sub_zero]) (by rwa [sub_zero]) (by rw [sub_zero]; linarith only [hdist,ha,hl])
  simp only [sub_zero] at hm
  have h₁ := Freezing.derivative C.toNormal (C.smoothM.of_le (by norm_num))
    hu (norm_pos_iff.mp hp)
  have h₂ : C.𝓜 =ᶠ[𝓝 y] (C.M ∘ C.P) := Filter.eventuallyEq_of_mem (C.base.1.mem_nhds hu) C.frozen
  rw [h₂.fderiv_eq,norm_sub_rev (C.M _)]
  have hH := (norm_nonneg _).trans hd
  let χ := ‖y‖ ^ ((C.β : ℝ) - 1)
  have hχ' : 0 ≤ χ := Real.rpow_nonneg (norm_nonneg _) _
  refine le_trans (b := C.L * χ * H + C.L * χ) (add_le_add (h₁.trans ?_) ?_) (by
    unfold χ; exact le_of_eq (by ring))
  · unfold χ
    gcongr
  · rw [inv_mul_le_iff₀ h₀,mul_comm (C.a y)]
    refine hm.trans ?_
    unfold χ
    gcongr

/-- Lemma 3.16 (lem:disk-metric, eq:disk:metric-change), the uniform
estimate restricted to any chosen late E. -/
theorem metric_change {E} (hE : E ∈ C.family) :
    ∃ B : ℝ, 0 < B ∧ ∃ V ∈ C.family, V ⊆ E ∧ ∀ y ∈ V, ∀ z ∈ C.D,
      ‖fderiv ℝ C.𝓜 y‖ + (C.a y)⁻¹ * ‖C.M (C.P (C.b (y,z))) - C.M (C.P y)‖ ≤
        B * ‖y‖ ^ ((C.β : ℝ) - 1) := by
  obtain ⟨H,hH,O,hO,hw,hb⟩ := late_bounded C
  obtain ⟨W,hW,_,hs⟩ := small_w C zero_lt_one
  obtain ⟨D,hD,hd⟩ := (C.toWidth.ratios_of_persistence C.toWidth.persistence_original).2
    (1 / 2) (by norm_num)
  have ht := C.toWidth.complete_family
  have hL := C.flow.hL
  refine ⟨C.L * (H+1),mul_pos hL (by linarith),_,
    ht.inter_mem hE (ht.inter_mem hO (ht.inter_mem hW hD)),inter_subset_left,?_⟩
  rintro y ⟨_,ho,hs',hd'⟩ z hz
  have hu := hO.1 ho
  have hp := C.width.2.1 y hu
  have h := hd y hu hd'
  rw [Real.norm_of_nonneg hp.le] at h
  apply annulus C (hw ho) hz _ h ((le_add_of_nonneg_left (by positivity)).trans (hb y ho z hz))
  exact (le_add_of_nonneg_right (by positivity)).trans ((le_add_of_nonneg_right
    (norm_nonneg _)).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans (hs y hs' z hz)))

#print axioms annulus
#print axioms metric_change

end DefinableGradient.NormalChart.DiskMetric
