module

public import DefinableGradient.DiskMetricEstimate

/-! # The uniform mixed bound for the normalized auxiliary matrix -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:aux-normalized). The
auxiliary estimate and eq:disk:source hold for the same E and j.
Both constants precede the arbitrary positive tolerance. -/
theorem aux_normalized :
    ∃ l : ℕ+, ∃ E ∈ C.family, IsOpen E ∧ E ⊆ C.W ∧ ∃ j : Point C.m → Point l,
      Bornology.IsBounded (j '' E) ∧ C.S.DefMap E j ∧ ContDiffOn ℝ 2 j E ∧
      (∀ y ∈ E, ‖gradient C.a y‖ ≤ 1) ∧ ∃ L κ : ℝ, 0 < L ∧ 0 < κ ∧
      ∀ ε : ℝ, 0 < ε → ∃ O ∈ C.family, O ⊆ E ∧ ∀ y ∈ O, ∀ z ∈ C.D, ∀ c, ∀ Z,
        (‖y‖ ^ ((C.β : ℝ) - 1) * ‖c‖ + ‖fderiv ℝ (fderiv ℝ C.P) y c‖ +
          ‖fderiv ℝ (gradient C.a) y c‖ + ‖fderiv ℝ (w C) (y, z) (c, Z)‖ +
          ‖fderiv ℝ C.N (C.b (y, z)) (tangent C (y, z) c Z)‖ ≤
          L * ‖fderiv ℝ j y c‖ + ε * ‖Z‖) ∧
        (let D := auxiliary C y z
         ‖toEuclideanLin (scale C y * (Dᵀ * A C y * D - baseline C y)) (concatenate c Z)‖ ≤
            κ * ‖fderiv ℝ j y c‖ + ε * ‖Z‖) := by
  obtain ⟨l,E,hE,ho,hs,j,hb,hd,hc,hg,L,hL,he⟩ := source C
  obtain ⟨B,hB,V,hV,_,hv⟩ := uniform C hE hg
  have h₀ : 0 < 2 * B := by linarith
  refine ⟨l,E,hE,ho,hs,j,hb,hd,hc,hg,L,2 * B * L,hL,mul_pos h₀ hL,?_⟩
  intro ε hε
  let δ := ε / (2 * B)
  have ht : δ ≤ ε := div_le_self hε.le (by linarith)
  obtain ⟨W,hW,hw,h⟩ := he δ (div_pos hε h₀)
  refine ⟨_,C.toWidth.complete_family.inter_mem hW hV,inter_subset_left.trans hw,?_⟩
  rintro y ⟨hy,hy'⟩ z hz c Z
  have h₁ := h y hy z hz c Z
  obtain ⟨hm,hY,hZ,hR,hS⟩ := hv y hy' z hz
  refine ⟨h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (norm_nonneg _))),?_⟩
  have h₂ := row_estimate C (hs (hw hy)) hz c Z hm hY hZ hR (hS c)
  refine h₂.trans ((mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (norm_nonneg _)).trans h₁) h₀.le).trans_eq ?_)
  unfold δ
  rw [mul_add,← mul_assoc,← mul_assoc (2 * B) (ε / (2 * B)),mul_div_cancel₀ _ h₀.ne']

#print axioms aux_normalized

end DefinableGradient.NormalChart.DiskMetric
