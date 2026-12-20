module

public import DefinableGradient.DiskMetricRoot

/-! # Smallness of the displacement and weighted width -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:late), transfer the
other-root estimate to the anchored foot without assuming that
the latter is the particular solution from Lemma 3.13. -/
theorem foot_bound {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ E ∈ C.family, E ⊆ C.W ∧ ∀ y ∈ E, ∀ z ∈ C.D,
      (C.a y)⁻¹ * (‖C.b (y, z) - y‖ + ‖fderiv ℝ (fun v ↦ C.b (y, v)) z‖) +
      ‖fderiv ℝ (fun u ↦ C.b (u, z)) y - 1‖ ≤ ε := by
  obtain ⟨V,hV,ho,φ,_,hr,he⟩ := other_root C
  obtain ⟨hI,hi⟩ := same_root C hV ho hr
  obtain ⟨F,hF,_,hf⟩ := he _ hε
  refine ⟨_,C.toWidth.complete_family.inter_mem hI hF,
    inter_subset_left.trans inter_subset_left,?_⟩
  rintro y ⟨hy,hy'⟩ z hz
  obtain ⟨h₁,_,h₂,h₃⟩ := hi y hy z hz
  rw [h₁,h₂,h₃]
  exact hf y hy' z hz

/-- Lemma 3.16 (lem:disk-metric, eq:disk:late), the weight term
tends to zero since the width is of smaller order than the base radius. -/
theorem weight_small {ε : ℝ} (hε : 0 < ε) :
    ∃ E ∈ C.family, ∀ y ∈ E, C.a y * ‖y‖ ^ ((C.β : ℝ) - 1) ≤ ε := by
  obtain ⟨E,hE,he⟩ := (C.toWidth.ratios_of_persistence C.toWidth.persistence_original).2 ε hε
  refine ⟨E,hE,fun y hy ↦ ?_⟩
  have hu := hE.1 hy
  have ha := C.width.2.1 _ hu
  have hp := he y hu hy
  rw [Real.norm_of_nonneg ha.le] at hp
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr (by rintro rfl; exact C.avoidsOrigin hu)
  have h₁ : ‖y‖ ≤ ‖C.P y‖ := by rw [C.position.2 _ hu]; exact Fourth.norm_first _ _
  have h₂ := C.position.1 hu
  rw [Metric.mem_ball,dist_zero_right] at h₂
  have hβ : 0 < (C.β : ℝ) := by exact_mod_cast C.flow.hβ.1
  have h := Real.rpow_le_rpow_of_exponent_ge hn (h₁.trans (h₂.le.trans C.flow.hε.2))
    (by linarith : (-1 : ℝ) ≤ (C.β : ℝ) - 1)
  rw [Real.rpow_neg_one] at h
  refine (mul_le_mul_of_nonneg_left h ha.le).trans ?_
  rw [← div_eq_mul_inv,div_le_iff₀ hn]
  exact hp

/-- Lemma 3.16 (lem:disk-metric), the specified root lies in the
one-width ball, uniformly over the entire disk. -/
theorem root_ball {y} (hy : y ∈ C.W) {z} (hz : z ∈ C.D) :
    C.b (y, z) ∈ C.U ∧ ‖C.b (y, z) - y‖ < C.a y := by
  have h := (C.branch y hy z hz).2.symm ▸ mem_singleton (C.b (y,z))
  exact ⟨h.1,h.2.1⟩

#print axioms foot_bound
#print axioms weight_small
#print axioms root_ball

end DefinableGradient.NormalChart.DiskMetric
