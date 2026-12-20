module

public import DefinableGradient.DiskMetricCombine

/-! # The product and physical estimates with separate late sets -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:product and eq:disk:physical),
the two estimates before intersecting their respective late sets.
The physical estimate is required only on 𝓞. -/
theorem separate :
    ∃ l : ℕ+, ∃ E ∈ C.family, IsOpen E ∧ E ⊆ C.W ∧ ∃ j : Point C.m → Point l,
      Bornology.IsBounded (j '' E) ∧ C.S.DefMap E j ∧ ContDiffOn ℝ 2 j E ∧
      ∃ κ' κ'' : ℝ, 1 ≤ κ' ∧ 1 ≤ κ'' ∧
      (∀ ε ∈ Ioo (0 : ℝ) 1, ∃ W ∈ C.family, W ⊆ E ∧ ∀ y ∈ W, ∀ z ∈ C.D, ∀ c Z,
        ‖toEuclideanLin (scale C y * (B C y z - baseline C y)) (concatenate c Z)‖ ≤
          κ' * ‖fderiv ℝ j y c‖ + ε * ‖Z‖) ∧
      (∀ ε ∈ Ioo (0 : ℝ) 1, ∃ Y ∈ C.family, Y ⊆ E ∧ ∀ y ∈ Y, ∀ z ∈ C.D, ∀ c Z,
        (y, z) ∈ C.𝓞 →
        ‖toEuclideanLin (scale C y * (physical C y z - baseline C y)) (concatenate c Z)‖ ≤
          κ'' * ‖fderiv ℝ j y c‖ + ε * ‖Z‖) := by
  obtain ⟨l,E,hE,ho,hs,j,hb,hd,hc,hg,L,κ,hL,hκ,he⟩ := product C
  obtain ⟨P,hP,V,hV,_,hv⟩ := pull C hE hg
  obtain ⟨H,hH,W,hW,_,hw⟩ := shape C
  let ρ := P * H * (P+1)
  have hr : 0 < ρ := by unfold ρ; positivity
  refine ⟨l,E,hE,ho,hs,j,hb,hd,hc,κ,ρ * L + κ,hκ,
    hκ.trans (le_add_of_nonneg_left (mul_pos hr hL).le),?_,?_⟩
  · intro ε hε
    obtain ⟨O,hO,ho',h⟩ := he ε hε
    exact ⟨O,hO,ho',fun y hy z hz c Z ↦ (h y hy z hz c Z).2⟩
  intro ε hε
  let δ := ε / (2 * ρ + 1)
  have hδ : 0 < δ := div_pos hε.1 (by positivity)
  have ht : δ ≤ ε := div_le_self hε.1.le (by linarith)
  have hd' : (2 * ρ + 1) * δ = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨O,hO,ho',h⟩ := he δ ⟨hδ,ht.trans_lt hε.2⟩
  obtain ⟨U,hU,hu⟩ := weight_small C hδ
  obtain ⟨F,hF,_,hf⟩ := frame_small C hδ
  have hm := C.toWidth.complete_family
  refine ⟨_,hm.inter_mem hO (hm.inter_mem hV (hm.inter_mem hW (hm.inter_mem hU hF))),
    inter_subset_left.trans ho',?_⟩
  rintro y ⟨hy,hy',hy'',hu',hf'⟩ z hz c Z hx
  have hχ := Real.rpow_nonneg (norm_nonneg y) ((C.β : ℝ) - 1)
  obtain ⟨h₁,h₂⟩ := h y hy z hz c Z
  obtain ⟨h₃,h₄⟩ := hv y hy' z hz
  have h₅ := physical_error C (hs (ho' hy)) hz c Z hP
    ((le_add_of_nonneg_right (norm_nonneg _)).trans h₃) (hw y hy'' z hz hx c Z)
  have h₆ := shape_terms hP hχ (norm_nonneg _) (norm_nonneg Z) (norm_nonneg _)
    (h₄ c Z).1 (hu y hu') (hf y hf' z hz) h₁
  exact (triangle _ _ _ _ _).trans ((add_le_add h₅ h₂).trans (combine hP hH hd' h₆))

#print axioms separate

end DefinableGradient.NormalChart.DiskMetric
