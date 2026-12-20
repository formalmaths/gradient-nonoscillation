module

public import DefinableGradient.DiskMetricRBound

/-! # Uniform estimates for the auxiliary matrix coefficients -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:aux-normalized), uniform
bounds for the five coefficients on a common late restriction. -/
theorem uniform {E} (hE : E ∈ C.family) (hg : ∀ y ∈ E, ‖gradient C.a y‖ ≤ 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ V ∈ C.family, V ⊆ E ∧ ∀ y ∈ V, ∀ z ∈ C.D,
      ‖C.M (C.P y)‖ ≤ B ∧ C.a y * ‖fderiv ℝ (fun x ↦ w C (x, z)) y‖ ≤ 1 ∧
      ‖fderiv ℝ (fun r ↦ w C (y, r)) z‖ ≤ 1 ∧
      ‖R C y z‖ ≤ B * ‖y‖ ^ ((C.β : ℝ) - 1) ∧ ∀ c,
      ‖toEuclideanLin (S C y z) c‖ ≤ B *
        (‖fderiv ℝ (fderiv ℝ C.P) y c‖ + ‖fderiv ℝ (gradient C.a) y c‖) := by
  obtain ⟨A,hA,V,hV,hs,hv⟩ := metric_change C hE
  obtain ⟨H,hH,F,hF,hw,hf⟩ := late_bounded C
  obtain ⟨W,hW,_,h⟩ := small_w C zero_lt_one
  let K := A + (1 + (C.K + 1)^2 + H)
  have hpos : 0 < H := by linarith
  have ha : A ≤ K := le_add_of_nonneg_right (by positivity)
  have hk : 1 + (C.K + 1)^2 + H ≤ K := le_add_of_nonneg_left hA.le
  have hh : H ≤ K := (le_add_of_nonneg_left (by positivity)).trans hk
  have hk₁ := hH.trans hh
  have hk₂ : K ≤ (K+1)*K := le_mul_of_one_le_left (by linarith) (by linarith)
  have ht := C.toWidth.complete_family
  refine ⟨_,hk₁.trans hk₂,_,ht.inter_mem hV (ht.inter_mem hF hW),inter_subset_left.trans hs,?_⟩
  rintro y ⟨hy,hy',hy''⟩ z hz
  have h₁ := h y hy'' z hz
  have h₂ := hf y hy' z hz
  have h₃ := hv y hy z hz
  have hp := C.width.2.1 y (hV.1 hy)
  have hm : ‖C.M (C.P y)‖ ≤ H := by
    linarith only [h₂,norm_nonneg (C.M (C.P (C.b (y,z)))),norm_nonneg (C.N (C.b (y,z))),
      norm_nonneg (fderiv ℝ C.P (C.b (y,z))),norm_nonneg (fderiv ℝ C.P y)]
  have hd : ‖fderiv ℝ C.P y‖ ≤ K := (le_add_of_nonneg_left (by positivity)).trans (h₂.trans hh)
  have hχ : 0 ≤ ‖y‖ ^ ((C.β : ℝ) - 1) := Real.rpow_nonneg (norm_nonneg _) _
  have hM : ‖fderiv ℝ C.𝓜 y‖ ≤ K * ‖y‖ ^ ((C.β : ℝ) - 1) :=
    (le_add_of_nonneg_right (by positivity)).trans (h₃.trans (mul_le_mul_of_nonneg_right ha hχ))
  have h₄ := (le_add_of_nonneg_right (norm_nonneg _)).trans h₁
  have h₅ := (le_add_of_nonneg_right (norm_nonneg _)).trans h₄
  have h₆ := (le_add_of_nonneg_right (by positivity)).trans h₅
  refine ⟨hm.trans (hh.trans hk₂),(le_add_of_nonneg_left (norm_nonneg _)).trans h₅,
    (le_add_of_nonneg_left (by positivity)).trans h₄,
    R_bound C hk₁ hχ hd (hg y (hs hy)) h₆ hM,fun c ↦ ?_⟩
  exact (S_bound C (hV.1 hy) c ((gamma_bound C (hw hy') hz h₆ hm).trans hk)
    (hm.trans hh) h₆).trans (mul_le_mul_of_nonneg_right hk₂ (by positivity))

#print axioms uniform

end DefinableGradient.NormalChart.DiskMetric
