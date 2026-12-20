module

public import DefinableGradient.SphereFieldSelection

/-! # From the metric defect to the two velocity errors -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {n : ℕ} {u : Point n → Point (C.m + 1)} {z : Point n → Point C.k}
  {p : Point (C.m + 1) × Point C.k}

open InnerProductSpace
variable {m k : ℕ}

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-first). Each component
of the pullback is bounded by the norm of the defect. Invert the
metric only on the parallel component. -/
theorem error_sum (hp : p ∈ sphere C) :
    ‖L.ePar p‖ + ‖L.ePerp p‖ ≤ 2 * C.H * ‖drift C L p‖ := by
  let G := L.gbar p.1
  have he := split_norm (m := C.m) hp.2 (drift C L p)
  have h := pull C L hp
  have he' : ‖toEuclideanLin G (L.ePar p)‖ ^ 2 + ‖L.ePerp p‖ ^ 2 = ‖drift C L p‖ ^ 2 := by
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change ‖toEuclideanLin (L.gbar p.1) (L.ePar p)‖ ^ 2 + _ = _
    simp only [Prod.fst_neg,Prod.snd_neg] at h₁ h₂
    rw [h₁,h₂,norm_neg,norm_neg,he]
  have h₁ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq he')
  have h₂ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq he')
  obtain ⟨hm,hb⟩ := metric_bounds C L
  have hG : ‖G⁻¹‖ ≤ C.H := (le_max_right _ _).trans (hb _ hp.1.1)
  have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr (hm _ hp.1.1).2.det_pos.ne'
  have hi : ‖toEuclideanLin G⁻¹ (toEuclideanLin G (L.ePar p))‖ ≤ C.H * ‖drift C L p‖ :=
    (l2_opNorm_mulVec G⁻¹ _).trans
      (mul_le_mul hG h₁ (norm_nonneg _) (zero_le_one.trans C.bounds.1))
  rw [← Rotation.act_mul,nonsing_inv_mul G hu,Rotation.act_one] at hi
  rw [mul_assoc,two_mul]
  exact add_le_add hi (h₂.trans (le_mul_of_one_le_left (norm_nonneg _) C.bounds.1))

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-first). Separate the
base, radial and projected velocities. -/
theorem velocity_norm (hp : p ∈ sphere C) :
    ‖L.b p‖ + ‖L.v p‖ ≤ 2 * ‖L.Y p‖ + p.1 (Fin.last C.m) * ‖L.Z p‖ := by
  have hb : ‖L.b p‖ ≤ ‖L.Y p‖ := by rw [(L.polar p hp).1]; exact Fourth.norm_first _ _
  have hr : ‖⟪p.2,L.v p⟫ • p.2‖ ≤ ‖L.Y p‖ := by
    rw [norm_smul,hp.2,mul_one,(L.polar p hp).1,← Barrier.scalarIsometry.norm_map ⟪p.2,L.v p⟫]
    exact chart_second_bound _ _
  have hz : ‖project p.2 (L.v p)‖ = p.1 (Fin.last C.m) * ‖L.Z p‖ := by
    rw [← (L.polar p hp).2,L.radius _ hp.1.1,norm_smul,Real.norm_of_nonneg hp.1.1.2.le]
  have hv := norm_add_le (project p.2 (L.v p)) (⟪p.2,L.v p⟫ • p.2)
  rw [hz,project,sub_add_cancel] at hv
  linarith

#print axioms error_sum
#print axioms velocity_norm

end DefinableGradient.Polar.Comparison
