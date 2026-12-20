module

public import DefinableGradient.DiskMetricDirection

/-! # The uniform mixed estimate for the observation -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:source), all five terms in the
mixed estimate, uniformly in both directions. The observation j and
the horizontal constant L are fixed before the tolerance is chosen. -/
theorem source :
    ∃ l : ℕ+, ∃ E ∈ C.family, IsOpen E ∧ E ⊆ C.W ∧ ∃ j : Point C.m → Point l,
      Bornology.IsBounded (j '' E) ∧ C.S.DefMap E j ∧ ContDiffOn ℝ 2 j E ∧
      (∀ y ∈ E, ‖gradient C.a y‖ ≤ 1) ∧ ∃ L : ℝ, 0 < L ∧
      ∀ ε : ℝ, 0 < ε → ∃ O ∈ C.family, O ⊆ E ∧ ∀ y ∈ O, ∀ z ∈ C.D, ∀ c, ∀ Z,
        ‖y‖ ^ ((C.β : ℝ) - 1) * ‖c‖ + ‖fderiv ℝ (fderiv ℝ C.P) y c‖ +
          ‖fderiv ℝ (gradient C.a) y c‖ + ‖fderiv ℝ (w C) (y, z) (c, Z)‖ +
          ‖fderiv ℝ C.N (C.b (y, z)) (tangent C (y, z) c Z)‖ ≤
          L * ‖fderiv ℝ j y c‖ + ε * ‖Z‖ := by
  obtain ⟨i,τ,hτ,_,E,hE,ho,hs,f,hb,hd,hc,hg,h⟩ := selection C
  obtain ⟨hb',hd',hc'⟩ := observation_data C hE ⟨hb,hd,hc⟩ hg
  have hβ : 0 < (C.β : ℝ) := by exact_mod_cast C.flow.hβ.1
  refine ⟨length C i,E,hE,ho,hs,observation C f,hb',hd',hc',hg,
    ((C.β : ℝ)⁻¹ + 1 + 1) + τ,by positivity,?_⟩
  intro ε hε
  obtain ⟨V,hV,_,hv⟩ := small_w C hε
  refine ⟨_,C.toWidth.complete_family.inter_mem hE hV,inter_subset_left,?_⟩
  rintro y ⟨hy,hy'⟩ z hz c Z
  obtain ⟨hf,hJ,ha,hr⟩ := block_bounds C hE ho hc hy c
  have hw := hv y hy' z hz
  have hpos := C.width.2.1 _ (hE.1 hy)
  rw [add_assoc] at hw
  have hmix := mixed_direction C (hs hy) hz c Z
    ((h y hy z hz c).trans (mul_le_mul_of_nonneg_left hf hτ.le))
    ((le_add_of_nonneg_left (by positivity)).trans hw)
  rw [add_assoc _ ‖fderiv ℝ (w C) _ _‖,add_mul,add_assoc (_ * _) (τ * _)]
  refine add_le_add ?_ hmix
  rw [add_mul,add_mul,one_mul]
  exact add_le_add (add_le_add hr hJ) ha

#print axioms source

end DefinableGradient.NormalChart.DiskMetric
