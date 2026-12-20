module

public import DefinableGradient.ClearanceMean
import Mathlib.Analysis.Calculus.MeanValue

/-! # Width variation and the scalar observation limit -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Width
open OMinimal Formula Minimum FrameWeighted

variable (C : Width)

/-- Lemma 3.8 (lem:clearance, eq:clear-width), on the entire closed ball
the derivative is small and the width has small relative variation. -/
theorem width_control {R τ : ℝ} (hr : 0 < R) (ht : 0 < τ) :
    ∃ V ∈ C.family, ∀ y ∈ V, ∀ z ∈ Metric.closedBall y (R * C.a y),
      z ∈ C.U ∧ |C.a z - C.a y| ≤ τ * C.a y ∧ ‖fderiv ℝ C.a z‖ ≤ τ := by
  let c := min τ (τ/R)
  have hc : 0 < c := lt_min ht (div_pos ht hr)
  obtain ⟨E,he,hsmall⟩ := C.small_derivative _ hc
  obtain ⟨V,hv,hball⟩ := C.persistence_original R hr E he
  refine ⟨V,hv,?_⟩
  intro y hy z hz
  have h := hball y hy
  have ha := C.width.2.1 _ (hv.1 hy)
  have hle (x) (hx : x ∈ Metric.closedBall y (R * C.a y)) : ‖fderiv ℝ C.a x‖ ≤ c :=
    (hsmall x (he.1 (h hx)) (h hx)).trans_eq (mul_one _)
  refine ⟨he.1 (h hz),?_,(hle z hz).trans (min_le_left _ _)⟩
  have hdiff (x) (hx : x ∈ Metric.closedBall y (R * C.a y)) : DifferentiableAt ℝ C.a x :=
    (C.width.1.contDiffAt (C.base.1.mem_nhds (he.1 (h hx)))).differentiableAt (by norm_num)
  have hh := (convex_closedBall y (R * C.a y)).norm_image_sub_le_of_norm_fderiv_le
    hdiff hle (Metric.mem_closedBall_self (mul_pos hr ha).le) hz
  rw [Real.norm_eq_abs] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left (show ‖z - y‖ ≤ R * C.a y by
    rwa [← dist_eq_norm,← Metric.mem_closedBall]) hc.le).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hr).mp (min_le_right _ _)) ha.le

/-- Lemma 3.8 (lem:clearance), the ε/8 neighborhood of the limit in
Lemma 3.5 belongs to the family on the original base. -/
theorem scalar_limit {E} (he : E ∈ C.family) {f : Point C.m → ℝ}
    (hb : Bornology.IsBounded (f '' E)) (hd : C.S.DefScalar E f) :
    ∃ p : ℝ, ∀ ε : ℝ, 0 < ε → {z ∈ E | |f z - p| < ε / 8} ∈ C.family := by
  obtain ⟨K,hK⟩ := isBounded_iff_forall_norm_le.mp hb
  have hnorm (v : Point 1) : ‖v‖ = |v 0| := by
    rw [← Real.norm_eq_abs,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq,Fin.sum_univ_one]
  have hb' : Bornology.IsBounded ((singletonCoord ∘ f) '' E) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨K,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [hnorm,← Real.norm_eq_abs]
    exact hK _ (mem_image_of_mem f hz)
  obtain ⟨p,hp⟩ := C.complete_family.convergence (q := ⟨1,one_pos⟩) he (singletonCoord ∘ f) hb' hd
  change Point 1 at p
  refine ⟨p 0,?_⟩
  intro ε hε
  have hr : 0 < ε/8 := by positivity
  let B := E ∩ (singletonCoord ∘ f) ⁻¹' Metric.ball p (ε/8)
  have hB : B ∈ C.family := by
    obtain ⟨V,hv,h⟩ := hp _ (half_pos hr)
    refine C.complete_family.supersets E he V hv B (inter_subset_left.trans he.1)
      (C.S.defSet_ball_preimage hd p _ hr) ?_
    rintro z ⟨hz,hz'⟩
    refine ⟨hz,Metric.mem_ball.mpr ?_⟩
    change Point C.m at z
    erw [dist_eq_norm]
    exact (h z hz hz').trans_lt (by rw [mul_one]; exact half_lt_self hr)
  have heq : B = {z ∈ E | |f z - p 0| < ε / 8} := by
    ext z
    change (z ∈ E ∧ singletonCoord (f z) ∈ Metric.ball p _) ↔ _
    erw [Metric.mem_ball,dist_eq_norm,hnorm]
    rfl
  exact heq ▸ hB

#print axioms width_control
#print axioms scalar_limit

end DefinableGradient.NormalChart.Width
