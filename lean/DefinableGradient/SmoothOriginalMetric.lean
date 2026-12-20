module

public import DefinableGradient.SmoothOriginalSylvester

/-! # Inversion and the off-diagonal sign -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Smooth
open Real Polynomial
open scoped ContDiff

open Matrix NormalChart NormalChart.FrameSmooth

/-- Proposition 9.1(iii)(a) (prop:smooth-crossings). The smooth
inverse on the strip and its off-diagonal entry by the adjugate formula. -/
theorem strip_metric {b c : ℝ → ℝ} (hb : b 0 = 0) (hc : c 0 = 0)
    (h₁ : ContDiff ℝ ∞ b) (h₂ : ContDiff ℝ ∞ c)
    {B : ℝ → Mat 2} (hB : ∀ x, B x = !![1 - b x * c x, b x; b x, 1]) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ M : Point 2 → Mat 2,
      let U := {w : Point 2 | w 0 ∈ Ioo (-δ) δ}
      ContDiffOn ℝ ∞ M U ∧ MetricValues U M ∧
      (∀ x ∈ Ioo (-δ) δ, ∀ y, (M (pair x y))⁻¹ = B x) ∧
      ∀ x ∈ Ioo (0 : ℝ) δ, (0 < b x ↔ M (pair x 0) 0 1 < 0) := by
  obtain ⟨δ, hδ, hpos⟩ := minors hb hc h₁.continuous h₂.continuous hB
  let V := fun w : Point 2 ↦ B (w 0)
  let M := fun w ↦ (V w)⁻¹
  have hp : ContDiff ℝ ∞ (fun w : Point 2 ↦ w 0) := contDiff_euclidean.mp contDiff_id 0
  have ha (i j : Fin 2) : ContDiff ℝ ∞ (fun w : Point 2 ↦ V w i j) := by
    simp only [V, hB]
    fin_cases i <;> fin_cases j
    · exact contDiff_const.sub ((h₁.comp hp).mul (h₂.comp hp))
    · exact h₁.comp hp
    · exact h₁.comp hp
    · exact contDiff_const
  have hd : ContDiff ℝ ∞ (fun w ↦ (V w).det) := by
    simp only [det_fin_two]
    exact ((ha 0 0).mul (ha 1 1)).sub ((ha 0 1).mul (ha 1 0))
  let A := fun w ↦ (V w).adjugate
  have had (i j : Fin 2) : ContDiff ℝ ∞ (fun w ↦ A w i j) := by
    simp only [A, adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · exact ha 1 1
    · exact (ha 0 1).neg
    · exact (ha 1 0).neg
    · exact ha 0 0
  have hA : ContDiff ℝ ∞ A := by
    have hs : ContDiff ℝ ∞ (flatten ∘ A) := contDiff_euclidean.mpr fun _ ↦ had _ _
    simpa only [unpack_matrix] using (readMatrix 2 2).contDiff.comp hs
  refine ⟨δ, hδ, M, ?_⟩
  intro U
  have hn (w : Point 2) (hw : w ∈ U) : (V w).det ≠ 0 := (hpos _ hw).det_pos.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ((hd.contDiffOn.inv hn).smul hA.contDiffOn).congr
    intro w hw
    change (V w)⁻¹ = (V w).det⁻¹ • (V w).adjugate
    rw [nonsing_inv_apply _ (isUnit_iff_ne_zero.mpr (hn w hw)),
      Units.val_inv_eq_inv_val, IsUnit.unit_spec]
  · intro w hw
    have h : (M w).PosDef := (hpos _ hw).inv
    exact ⟨by rw [← conjTranspose_eq_transpose_of_trivial, h.isHermitian.eq], h⟩
  · intro x hx y
    exact nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hpos x hx).det_pos.ne')
  · intro x hx
    have hd := (hpos x ⟨(neg_neg_of_pos hδ.1).trans hx.1, hx.2⟩).det_pos
    change 0 < b x ↔ (B x)⁻¹ 0 1 < 0
    rw [nonsing_inv_apply _ (isUnit_iff_ne_zero.mpr hd.ne'), adjugate_fin_two,
      Units.val_inv_eq_inv_val, IsUnit.unit_spec]
    have hb' : B x 0 1 = b x := by rw [hB]; rfl
    change 0 < b x ↔ (B x).det⁻¹ * -B x 0 1 < 0
    rw [hb', mul_neg, neg_lt_zero, mul_pos_iff_of_pos_left (inv_pos.mpr hd)]

#print axioms strip_metric

end DefinableGradient.Examples.Smooth
