module

public import DefinableGradient.DiskMetricProjection

/-! # Comparing radii before freezing the metric at the foot -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored) {y : Point C.m} {z : Point C.k}

/-- Lemma 3.16 (lem:disk-metric, eq:disk:shape), compare χ at
the lifted radius and at the base radius using 2|b−y| ≤ |y|. -/
theorem radius_weight (hy : y ∈ C.U) {b : Point C.m} (hb : 2 * ‖b - y‖ ≤ ‖y‖) (r : ℝ) :
    ‖concatenate b (singletonCoord r)‖ ^ ((C.β : ℝ) - 1) ≤
      2 * ‖y‖ ^ ((C.β : ℝ) - 1) := by
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr (by rintro rfl; exact C.avoidsOrigin hy)
  have h₁ : ‖y‖ / 2 ≤ ‖b‖ := by
    have h := norm_sub_norm_le y b
    rw [norm_sub_rev] at h
    linarith
  have hβ : (C.β : ℝ) ≤ 1 := by exact_mod_cast C.flow.hβ.2
  have hβ' : 0 < (C.β : ℝ) := by exact_mod_cast C.flow.hβ.1
  have ht : (2 : ℝ)⁻¹ ≤ (2 : ℝ) ^ ((C.β : ℝ) - 1) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine (Real.rpow_le_rpow_of_nonpos (half_pos hn) (h₁.trans (Fourth.norm_first _ _))
    (sub_nonpos.mpr hβ)).trans ?_
  rw [Real.div_rpow hn.le zero_le_two,div_le_iff₀ (by positivity)]
  refine le_trans (b := 2 * ‖y‖ ^ ((C.β : ℝ) - 1) * (2 : ℝ)⁻¹) (by ring_nf; exact le_rfl) ?_
  exact mul_le_mul_of_nonneg_left ht (by positivity)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:shape), the geometric
conditions for the freezing bound and the comparison of weights. -/
theorem shape_base {H : ℝ} (hH : 1 ≤ H) :
    ∃ V ∈ C.family, V ⊆ C.W ∧ ∀ y ∈ V, ∀ z ∈ C.D,
      ‖C.P (C.b (y, z))‖ ≤ C.ε / 2 ∧
      ‖C.a y • z‖ * ‖fderiv ℝ C.N (C.b (y, z))‖ ≤ 1 ∧
      H * ‖C.a y • z‖ ≤ ‖C.b (y, z)‖ ∧
      ‖concatenate (C.b (y, z)) (singletonCoord ‖C.a y • z‖)‖ ^ ((C.β : ℝ) - 1) ≤
        2 * ‖y‖ ^ ((C.β : ℝ) - 1) := by
  have hK := C.hK
  have hk : 1 ≤ C.K + 1 := by linarith
  have hp : 0 < H := by linarith
  have hq : 0 < C.K + 1 := by linarith
  obtain ⟨U,hU,_,_,hu⟩ := Foot.coefficient_base C.toDisk
  obtain ⟨F,hF,hf⟩ := C.toWidth.persistence_original 1 zero_lt_one U hU
  obtain ⟨W,hW,hs,hw⟩ := frame_small C (inv_pos.mpr hq)
  obtain ⟨D,hD,hd⟩ := (C.toWidth.ratios_of_persistence C.toWidth.persistence_original).2
    (2 * H * (C.K + 1))⁻¹ (by positivity)
  have ht := C.toWidth.complete_family
  refine ⟨_,ht.inter_mem hW (ht.inter_mem hF hD),inter_subset_left.trans hs,?_⟩
  rintro y ⟨hy,hy',hy''⟩ z hz
  have ha := C.width.2.1 y (hW.1 hy)
  have h₀ := (root_ball C (hs hy) hz).2.le
  have hb : C.b (y,z) ∈ U := by
    apply hf y hy'
    rwa [Metric.mem_closedBall,dist_eq_norm,one_mul]
  have hz' : ‖z‖ ≤ C.K + 1 := by
    rw [C.disk,Metric.mem_ball,dist_zero_right] at hz
    exact hz.le
  have hl := hd y (hW.1 hy) hy''
  rw [Real.norm_of_nonneg ha.le,le_inv_mul_iff₀ (by positivity)] at hl
  have h₁ : 2 * ‖C.b (y,z) - y‖ ≤ ‖y‖ := by
    refine le_trans ?_ hl
    exact mul_le_mul ((le_mul_of_one_le_right zero_le_two hH).trans
      (le_mul_of_one_le_right (by positivity) hk)) h₀ (norm_nonneg _) (by positivity)
  refine ⟨(hu _ hb).1,?_,?_,radius_weight C (hW.1 hy) h₁ _⟩
  · rw [norm_smul,Real.norm_of_nonneg ha.le,mul_comm (C.a y),mul_assoc]
    exact (mul_le_mul hz' (hw y hy z hz) (by positivity) hq.le).trans_eq (mul_inv_cancel₀ hq.ne')
  · have h := norm_sub_norm_le y (C.b (y,z))
    rw [norm_sub_rev] at h
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz' ha.le) hp.le).trans ?_
    linarith only [hl,h,h₁]

#print axioms radius_weight
#print axioms shape_base

end DefinableGradient.NormalChart.DiskMetric
