module

public import DefinableGradient.DiskMetricReplace

/-! # The product metric estimate on the full disk -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

/-- Lemma 3.16 (lem:disk-metric, eq:disk:product and eq:disk:physical),
the triangle inequality for a normalized matrix difference. -/
theorem triangle {n : ℕ} (L B D G : Mat n) (x : Point n) :
    ‖toEuclideanLin (L * (B - G)) x‖ ≤
      ‖toEuclideanLin (L * (B - D)) x‖ + ‖toEuclideanLin (L * (D - G)) x‖ := by
  refine le_trans (le_of_eq ?_) (norm_add_le _ _)
  rw [← LinearMap.add_apply,← map_add,← Matrix.mul_add,sub_add_sub_cancel]

variable (C : Anchored)

/-- Lemma 3.16(i) (lem:disk-metric, eq:disk:product), the product
estimate on the entire disk. Retain the two terms from eq:disk:source
that will be needed to compare the physical metric on the very same E. -/
theorem product :
    ∃ l : ℕ+, ∃ E ∈ C.family, IsOpen E ∧ E ⊆ C.W ∧ ∃ j : Point C.m → Point l,
      Bornology.IsBounded (j '' E) ∧ C.S.DefMap E j ∧ ContDiffOn ℝ 2 j E ∧
      (∀ y ∈ E, ‖gradient C.a y‖ ≤ 1) ∧ ∃ L κ : ℝ, 0 < L ∧ 1 ≤ κ ∧
      ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ O ∈ C.family, O ⊆ E ∧ ∀ y ∈ O, ∀ z ∈ C.D, ∀ c, ∀ Z,
        (‖y‖ ^ ((C.β : ℝ) - 1) * ‖c‖ +
          ‖fderiv ℝ C.N (C.b (y, z)) (tangent C (y, z) c Z)‖ ≤
          L * ‖fderiv ℝ j y c‖ + ε * ‖Z‖) ∧
        ‖toEuclideanLin (scale C y * (B C y z - baseline C y)) (concatenate c Z)‖ ≤
          κ * ‖fderiv ℝ j y c‖ + ε * ‖Z‖ := by
  obtain ⟨l,E,hE,ho,hs,j,hb,hd,hc,hg,L,κ,hL,_,he⟩ := aux_normalized C
  obtain ⟨P,hP,V,hV,_,hv⟩ := pull C hE hg
  obtain ⟨H,hH,W,hW,_,hw⟩ := metric_change C hE
  let ρ := P * H * P
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine ⟨l,E,hE,ho,hs,j,hb,hd,hc,hg,L,max 1 (ρ * L + κ),hL,le_max_left _ _,?_⟩
  intro ε hε
  let δ := ε / (2 * ρ + 1)
  have hδ : 0 < δ := div_pos hε.1 (by positivity)
  have ht : δ ≤ ε := div_le_self hε.1.le (by linarith)
  obtain ⟨O,hO,ho',h⟩ := he δ hδ
  obtain ⟨U,hU,hu⟩ := weight_small C hδ
  have ht' := C.toWidth.complete_family
  refine ⟨_,ht'.inter_mem hO (ht'.inter_mem hV (ht'.inter_mem hW hU)),
    inter_subset_left.trans ho',?_⟩
  rintro y ⟨hy,hy',hy'',hy₀⟩ z hz c Z
  obtain ⟨hs',haux⟩ := h y hy z hz c Z
  obtain ⟨hT,hD⟩ := hv y hy' z hz
  have hm := (le_add_of_nonneg_left (norm_nonneg _)).trans (hw y hy'' z hz)
  have hrep := replacement C (hs (ho' hy)) hz c Z hP hH hm
    ((le_add_of_nonneg_left (norm_nonneg _)).trans hT) (hD c Z).2
  have h₁ := (add_le_add ((le_add_of_nonneg_right (norm_nonneg _)).trans
    ((le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))))
    le_rfl).trans hs'
  refine ⟨h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (norm_nonneg _))),?_⟩
  have h₂ := (le_add_of_nonneg_right (norm_nonneg _)).trans h₁
  have h₃ := mul_le_mul_of_nonneg_right (hu y hy₀) (norm_nonneg Z)
  have h₄ := hrep.trans (mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) hρ.le)
  refine (triangle _ _ _ _ _).trans ((add_le_add h₄ haux).trans ?_)
  have heq : (2 * ρ + 1) * δ = ε := mul_div_cancel₀ _ (by positivity)
  refine le_trans (b := (ρ * L + κ) * ‖fderiv ℝ j y c‖ + ε * ‖Z‖) ?_
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) le_rfl)
  rw [← heq]
  apply le_of_eq
  unfold ρ
  ring

#print axioms triangle
#print axioms product

end DefinableGradient.NormalChart.DiskMetric
