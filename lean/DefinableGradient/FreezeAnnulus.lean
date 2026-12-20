module

public import DefinableGradient.FreezeUniform

/-! # Metric comparison off the point base -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Freezing
open Matrix Barrier.NoReturn

variable (C : Normal) {u : Point C.m} {v : Point C.k} {A : ℝ}

/-- Lemma 3.11 (nri:freezing), τ at the joint radius. -/
def weight (u : Point C.m) (v : Point C.k) : ℝ :=
  ‖concatenate u (singletonCoord ‖v‖)‖ ^ ((C.β : ℝ) - 1)

/-- Lemma 3.11 (nri:freezing), radius in the definition of τ. -/
theorem radius_sq (u : Point C.m) (v : Point C.k) :
    ‖concatenate u (singletonCoord ‖v‖)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [Fourth.norm_cat,EuclideanSpace.norm_sq_eq (singletonCoord _),Fin.sum_univ_one]
  simp [singletonCoord]

/-- Lemma 3.11 (nri:freezing, eq:disk:annular), compare the radii in
positive base dimension before invoking the annular bound. -/
theorem compare_radius (hu : u ∈ C.U) (hpos : 0 < ‖u‖ + ‖v‖) (ha : 2 ≤ A)
    (hs : 2 * A * ‖v‖ ≤ ‖u‖) :
    0 < ‖C.P u‖ ∧ 2 * A * ‖v‖ ≤ ‖C.P u‖ ∧
    ‖C.P u‖ ^ ((C.β : ℝ) - 1) ≤ 2 * weight C u v := by
  have hv : ‖v‖ ≤ ‖u‖ := by nlinarith [norm_nonneg v]
  have hup : 0 < ‖u‖ := by linarith
  have hpu : ‖u‖ ≤ ‖C.P u‖ := by rw [C.position.2 _ hu]; exact Fourth.norm_first _ _
  refine ⟨hup.trans_le hpu,hs.trans hpu,?_⟩
  let r := ‖concatenate u (singletonCoord ‖v‖)‖
  have hr : 0 < r := hup.trans_le (Fourth.norm_first _ _)
  have hr' : r / 2 ≤ ‖C.P u‖ := by
    refine le_trans ?_ hpu
    rw [div_le_iff₀ two_pos,← sq_le_sq₀ hr.le (by positivity)]
    unfold r
    rw [radius_sq]
    nlinarith [sq_le_sq₀ (norm_nonneg v) hup.le |>.mpr hv]
  have hβ : (C.β : ℝ) ≤ 1 := by exact_mod_cast C.flow.hβ.2
  have hβ' : 0 < (C.β : ℝ) := by exact_mod_cast C.flow.hβ.1
  have ht : (2 : ℝ) ^ ((C.β : ℝ) - 1) ≥ (2 : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine (Real.rpow_le_rpow_of_nonpos (half_pos hr) hr' (sub_nonpos.mpr hβ)).trans ?_
  rw [Real.div_rpow hr.le zero_le_two,div_le_iff₀ (by positivity)]
  change r ^ _ ≤ 2 * r ^ _ * _
  exact le_trans (by ring_nf; exact le_rfl : r ^ ((C.β : ℝ) - 1) ≤
    2 * r ^ ((C.β : ℝ) - 1) * (2 : ℝ)⁻¹) (by gcongr)

/-- Lemma 3.11 (nri:freezing, eq:disk:annular), both positive-base estimates. -/
theorem positive_base (hc : ContDiffOn ℝ 1 (C.M ∘ C.P) C.U)
    (h : (u, v) ∈ C.T ∩ C.Φ ⁻¹' Metric.ball 0 C.ε) (hpos : 0 < ‖u‖ + ‖v‖)
    (ha : 2 ≤ A) (hn : ‖C.N u‖ ≤ A) (hd : ‖fderiv ℝ C.P u‖ ≤ A)
    (hs : 2 * A * ‖v‖ ≤ ‖u‖) :
    ‖C.M (C.Φ (u, v)) - C.M (C.P u)‖ ≤ 2 * C.L * A * weight C u v * ‖v‖ ∧
    ‖fderiv ℝ (C.M ∘ C.P) u‖ ≤ 2 * C.L * A * weight C u v := by
  have hu : u ∈ C.U := (C.tube.1 h.1).1
  obtain ⟨hp,hv,ht⟩ := compare_radius C hu hpos ha hs
  have he : ‖C.P u - C.Φ (u, v)‖ ≤ A * ‖v‖ := by
    rw [norm_sub_rev,C.expression _ h.1,add_sub_cancel_left]
    exact (chart_action_bound _ _).trans (by gcongr)
  have hx := C.position.1 hu
  have hx' : ‖C.P u‖ < C.ε := by simpa only [Metric.mem_ball,dist_zero_right] using hx
  have hm := C.flow.annular ⟨_,hx⟩ ⟨C.Φ (u, v),h.2⟩
    (by rwa [sub_zero]) (by rwa [sub_zero]) (by
      rw [sub_zero]
      rw [mul_assoc] at hv
      exact (mul_le_mul_of_nonneg_left he zero_le_two).trans hv)
  simp only [sub_zero] at hm
  have hL := C.flow.hL
  have ht' : 0 ≤ weight C u v := Real.rpow_nonneg (norm_nonneg _) _
  have ha' : 0 < A := by linarith
  constructor
  · rw [norm_sub_rev]
    refine hm.trans (le_trans (b := C.L * (2 * weight C u v) * (A * ‖v‖)) ?_
      (by ring_nf; exact le_rfl))
    gcongr
  · refine (derivative C hc hu (norm_pos_iff.mp hp)).trans
      (le_trans (b := C.L * (2 * weight C u v) * A) ?_ (by ring_nf; exact le_rfl))
    gcongr

#print axioms compare_radius
#print axioms positive_base

end DefinableGradient.NormalChart.Freezing
