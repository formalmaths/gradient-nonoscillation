module

public import DefinableGradient.PolarTestPositive

/-! # The two radial thresholds for the same test -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.PolarTests
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits FrameWeighted

variable (C : Data) {W O : Set (Point C.m)} {a : Point C.m → ℝ}
    {R p τ : ℝ} {t : ℝ} {b : Point C.m}

/-- Lemma 4.4 (lem:polar-type, eq:polar-both). Use the small
tolerance α and the large tolerance 2R simultaneously. -/
theorem both (hw : W ∈ C.baseFamily) (ho : IsOpen W)
    (hd : C.S.DefScalar W a) (hc : ContDiffOn ℝ 1 a W)
    (ha : ∀ y ∈ W, 0 < a y) (hR : 1 < R) :
    let α := (4 * (C.m + 1 : ℝ) * R^2)⁻¹
    let ζ := 2*R + 2*(C.m + 1 : ℝ)*R^2
    ∃ G ∈ C.exterior, G ⊆ C.positiveTimes ∧ ∀ t ∈ G, ball C t R ⊆ W ∧
      ∀ b ∈ ball C t R, (a (C.B t) ≤ α * C.ρ t → a b < C.ρ t / R) ∧
        (ζ * C.ρ t ≤ a (C.B t) → R * C.ρ t < a b) := by
  intro α ζ
  have hr := zero_lt_one.trans hR
  have hα : 0 < α := by unfold α; positivity
  have he : (C.m + 1 : ℝ) * R * α = (4 * R)⁻¹ := by
    unfold α
    field_simp
  have hle : α ≤ (4 * R)⁻¹ := by
    rw [← he]
    exact le_mul_of_one_le_left hα.le
      (one_le_mul_of_one_le_of_one_le (by simp) hR.le)
  obtain ⟨A,hA,hsa,h₁⟩ := positive C hw ho hd hc ha hR hα
  obtain ⟨B,hB,hsb,h₂⟩ := positive C hw ho hd hc ha hR (show 0 < 2 * R by positivity)
  refine ⟨_,(exterior_original C).1.1.inter hA hB,inter_subset_left.trans hsa,?_⟩
  intro t ht
  have hρ : 0 < C.ρ t := (hsa ht.1).2
  refine ⟨(h₁ _ ht.1).1,?_⟩
  intro b hb
  constructor
  · intro hsmall
    rcases (h₁ _ ht.1).2 with h|h
    · have hdiff := (abs_le.mp (h b hb)).2
      rw [he] at hdiff
      have hl := hsmall.trans (mul_le_mul_of_nonneg_right hle hρ.le)
      have hid : (4*R)⁻¹ * C.ρ t = (C.ρ t/R)/4 := by field_simp
      linarith only [hdiff,hl,hid,div_pos hρ hr]
    · exact False.elim ((h _ (Metric.mem_closedBall_self (mul_pos hr hρ).le)).not_ge hsmall)
  · intro hlarge
    rcases (h₂ _ ht.2).2 with h|h
    · have hdiff := (abs_le.mp (h b hb)).1
      unfold ζ at hlarge
      linarith only [hdiff,hlarge,mul_pos hr hρ]
    · exact lt_trans (by linarith only [mul_pos hr hρ]) (h b hb)

#print axioms both

end DefinableGradient.Excursions.PolarTests
