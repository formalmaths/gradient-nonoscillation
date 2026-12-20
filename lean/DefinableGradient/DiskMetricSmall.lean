module

public import DefinableGradient.DiskMetricChord

/-! # Uniform smallness of the chord and its scaled derivatives -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:small-w), the two vertical
derivatives. The scale in D_z b cancels against the width. -/
theorem vertical {y} (hy : y ∈ C.W) {z} (hz : z ∈ C.D) {H t : ℝ}
    (hb : ‖fderiv ℝ C.P (C.b (y, z))‖ ≤ H)
    (hn : C.a y * ‖fderiv ℝ C.N (C.b (y, z))‖ ≤ 1)
    (hd : ‖fderiv ℝ (fun r ↦ C.b (y, r)) z‖ ≤ C.a y * t) :
    ‖fderiv ℝ (fun r ↦ w C (y, r)) z‖ ≤ H * t ∧
    ‖fderiv ℝ (fun r ↦ C.N (C.b (y, r))) z‖ ≤ t := by
  have h₀ := C.width.2.1 _ (C.baseW.1.1 hy)
  have ht := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hd) h₀
  obtain ⟨_,hz',hN⟩ := chord_derivatives C hy hz
  constructor
  · rw [← mul_le_mul_iff_right₀ h₀,← Real.norm_of_nonneg h₀.le,← norm_smul,hz',
      Real.norm_of_nonneg h₀.le,mul_left_comm]
    exact ((fderiv ℝ C.P _).opNorm_comp_le _).trans
      (mul_le_mul hb hd (norm_nonneg _) ((norm_nonneg _).trans hb))
  · rw [hN]
    refine ((fderiv ℝ C.N _).opNorm_comp_le _).trans
      ((mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans ?_)
    rw [mul_left_comm,← mul_assoc]
    exact mul_le_of_le_one_left ht hn

/-- Lemma 3.16 (lem:disk-metric, eq:disk:small-w), all four chord
and frame terms on a common member for every positive tolerance. -/
theorem small_w {ε : ℝ} (hε : 0 < ε) :
    ∃ E ∈ C.family, E ⊆ C.W ∧ ∀ y ∈ E, ∀ z ∈ C.D,
      ‖w C (y, z)‖ + C.a y * ‖fderiv ℝ (fun x ↦ w C (x, z)) y‖ +
      ‖fderiv ℝ (fun r ↦ w C (y, r)) z‖ + ‖fderiv ℝ (fun r ↦ C.N (C.b (y, r))) z‖ ≤ ε := by
  obtain ⟨H,hH,hb⟩ := tangent_ball C
  let L := 4 * H + 2
  have hL : 0 < L := by unfold L; linarith
  let t := min (1/2) (ε/L)
  have ht : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨by unfold t; positivity,(min_le_left _ _).trans_lt (by norm_num)⟩
  obtain ⟨V,hV,hv⟩ := hb t ht.1
  obtain ⟨F,hF,hsub,hf⟩ := late_small C ht
  refine ⟨_,C.toWidth.complete_family.inter_mem hF hV,inter_subset_left.trans hsub,?_⟩
  rintro y ⟨hy,hy'⟩ z hz
  have hy₀ := hsub hy
  have ha := C.width.2.1 _ (hF.1 hy)
  have h := hf y hy z hz
  have h₁ : 0 ≤ C.a y * ‖y‖ ^ ((C.β : ℝ) - 1) := by positivity
  have h₂ := (le_add_of_nonneg_right h₁).trans h
  have h₃ := (le_add_of_nonneg_right (by positivity)).trans h₂
  have h₄ := (le_add_of_nonneg_right (norm_nonneg _)).trans h₃
  have h₅ := (le_add_of_nonneg_right (by positivity)).trans h₄
  have h₆ := (le_add_of_nonneg_right (by positivity)).trans h₅
  have h₇ := (le_add_of_nonneg_left (norm_nonneg _)).trans h₅
  have h₈ := (le_add_of_nonneg_left (by positivity)).trans h₄
  have hg := ((le_add_of_nonneg_left (by positivity)).trans h₃).trans ht.2.le
  have hn := ((le_add_of_nonneg_left (by positivity)).trans h₂).trans ht.2.le
  have hball := hv _ hy'
  have hu : C.b (y,z) ∈ Metric.closedBall y (C.a y) := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (root_ball C hy₀ hz).2.le
  have hw := chord_norm C hy₀ hz hball ((inv_mul_le_iff₀ ha).mp h₈)
  have hx := chord_horizontal C hy₀ hz hball hg hw h₆
  obtain ⟨hz₁,hz₂⟩ := vertical C hy₀ hz (hball _ hu).2.1 hn ((inv_mul_le_iff₀ ha).mp h₇)
  have he : L * t ≤ ε := by rw [mul_comm]; exact (le_div_iff₀ hL).mp (min_le_right _ _)
  exact (add_le_add (add_le_add (add_le_add hw hx) hz₁) hz₂).trans
    (le_trans (le_of_eq (by unfold L; ring)) he)

#print axioms vertical
#print axioms small_w

end DefinableGradient.NormalChart.DiskMetric
