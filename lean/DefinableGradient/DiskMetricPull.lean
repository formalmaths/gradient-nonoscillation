module

public import DefinableGradient.DiskMetricComponents

/-! # Both uniform pullback estimates -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:pull), both directional
bounds and both normalized transposes, uniformly on one late set. -/
theorem pull {E} (hE : E ∈ C.family) (hg : ∀ y ∈ E, ‖gradient C.a y‖ ≤ 1) :
    ∃ P : ℝ, 0 < P ∧ ∃ V ∈ C.family, V ⊆ E ∧ ∀ y ∈ V, ∀ z ∈ C.D,
      ‖scale C y * (T C y z)ᵀ‖ + ‖scale C y * (auxiliary C y z)ᵀ‖ ≤ P * (C.a y)⁻¹ ∧
      ∀ c Z, ‖tangent C (y, z) c Z‖ + ‖normal C (y, z) c Z‖ ≤
        P * (‖c‖ + C.a y * ‖Z‖) ∧ ‖toEuclideanLin (auxiliary C y z) (concatenate c Z)‖ ≤
        P * (‖c‖ + C.a y * ‖Z‖) := by
  obtain ⟨H,hH,V,hV,hs,hv⟩ := late_bounded C
  obtain ⟨W,hW,_,hw⟩ := foot_bound C (ε := 1/2) (by constructor <;> norm_num)
  have ht := C.toWidth.complete_family
  let p := H * (C.K + 3)
  have hK := C.hK
  have hk : 0 < C.K + 3 := by linarith
  have hh : 0 < H := by linarith
  have hp : 0 < p := mul_pos hh hk
  have hkp : C.K + 3 ≤ p := le_mul_of_one_le_left hk.le hH
  have hpp : p ≤ 4 * p := by linarith
  refine ⟨4 * p,by positivity,_,ht.inter_mem hE (ht.inter_mem hV hW),inter_subset_left,?_⟩
  rintro y ⟨he,hy,hy'⟩ z hz
  have h₀ := C.width.2.1 y (hV.1 hy)
  have h₁ := components C (hs hy) hz (hg y he) ((hw y hy' z hz).trans (by norm_num))
  have h₂ : ‖fderiv ℝ C.P (C.b (y,z))‖ ≤ H :=
    (le_add_of_nonneg_left (by positivity)).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans (hv y hy z hz))
  have h₃ (c Z) : ‖toEuclideanLin (T C y z) (concatenate c Z)‖ ≤ p * (‖c‖ + C.a y * ‖Z‖) := by
    rw [T_action C (hs hy) hz]
    exact (cat_bound _ _).trans ((h₁ c Z).trans (mul_le_mul_of_nonneg_right hkp (by positivity)))
  have h₄ (c Z) : ‖toEuclideanLin (auxiliary C y z) (concatenate c Z)‖ ≤
      p * (‖c‖ + C.a y * ‖Z‖) := by
    rw [auxiliary_action C (hs hy) hz]
    refine (cat_bound _ _).trans ?_
    unfold p
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h₁ c Z) hh.le)
    rw [mul_add]
    exact add_le_add (((fderiv ℝ C.P _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))) (le_mul_of_one_le_left (norm_nonneg _) hH)
  refine ⟨(add_le_add (scaled_transpose C (hV.1 hy) hp.le h₃)
    (scaled_transpose C (hV.1 hy) hp.le h₄)).trans_eq (by ring),fun c Z ↦ ?_⟩
  exact ⟨(h₁ c Z).trans (mul_le_mul_of_nonneg_right (hkp.trans hpp) (by positivity)),
    (h₄ c Z).trans (mul_le_mul_of_nonneg_right hpp (by positivity))⟩

#print axioms pull

end DefinableGradient.NormalChart.DiskMetric
