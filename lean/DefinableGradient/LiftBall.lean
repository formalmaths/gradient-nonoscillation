module

public import DefinableGradient.LiftSampleCover

/-! # Unit width balls and displacement comparisons -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}
    {U S : Set (Point C.m)}

/-- Lemma 4.11 (nri:pk:lift, eq:lift-ball). Use 3.8(iv) with the
zero scalar observation and tolerance 1/2. -/
theorem balls (hU : U ∈ C.family) (ho : IsOpen U) :
    ∃ S ∈ C.family, S ⊆ U ∧ ∀ b ∈ S, ∀ c ∈ Metric.closedBall b (C.a b),
      c ∈ U ∧ (C.a b)⁻¹ * C.a c ∈ Icc (1 / 2 : ℝ) 2 := by
  have hb : Bornology.IsBounded ((fun _ : Point C.m ↦ (0 : Point 1)) '' U) :=
    (isCompact_singleton (x := (0 : Point 1))).isBounded.subset (fun _ ⟨_,_,he⟩ ↦ he.symm)
  have hd := C.S.defConst (n := ⟨C.m,C.positiveDim⟩) (m := 1) hU.2.1 0
  obtain ⟨S,hS,h⟩ := (clearance_original C.toWidth).2.2.2 1 (1/2) one_pos (by norm_num)
    1 U hU ho (fun _ ↦ 0) hb hd contDiffOn_const
  simp only [one_mul] at h
  refine ⟨S,hS,fun b h' ↦ (h b h' b (Metric.mem_closedBall_self
    (C.width.2.1 _ (hS.1 h')).le)).1,?_⟩
  intro b hb c hc
  obtain ⟨hu,h'⟩ := h b hb c hc
  have ha := C.width.2.1 _ (hS.1 hb)
  have he : |(C.a b)⁻¹ * C.a c - 1| ≤ 1/2 :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans
      ((le_add_of_nonneg_right (mul_nonneg ha.le (norm_nonneg _))).trans h')
  have hh := abs_le.mp he
  exact ⟨hu,by constructor <;> linarith⟩

/-- Lemma 4.11 (nri:pk:lift, eq:lift-displacements). In the two
directions use the same unscaled displacement of the base points. -/
theorem displacements (hb : b ∈ C.U) (hc : c ∈ C.U) (hd : c ∈ Metric.closedBall b (C.a b))
    (hr : (C.a b)⁻¹ * C.a c ∈ Icc (1 / 2 : ℝ) 2) (z : Point (C.m + 1)) :
    ‖displacement C c z‖ ≤ 2 * (1 + ‖displacement C b z‖) ∧
    ‖displacement C b z‖ ≤ 2 * (1 + ‖displacement C c z‖) := by
  have ha := C.width.2.1 b hb
  have ha' := C.width.2.1 c hc
  have h₁ := (le_inv_mul_iff₀ ha).mp hr.1
  have h₂ := (inv_mul_le_iff₀ ha).mp hr.2
  have hb' : ‖z - horizontal b‖ = C.a b * ‖displacement C b z‖ := by
    rw [displacement,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,
      mul_inv_cancel_left₀ ha.ne']
  have hc' : ‖z - horizontal c‖ = C.a c * ‖displacement C c z‖ := by
    rw [displacement,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha').le,
      mul_inv_cancel_left₀ ha'.ne']
  have h := norm_sub_le_norm_sub_add_norm_sub z (horizontal b) (horizontal c)
  have h' := norm_sub_le_norm_sub_add_norm_sub z (horizontal c) (horizontal b)
  rw [hb',hc',← map_sub,horizontal_norm,norm_sub_rev b c] at h
  rw [hb',hc',← map_sub,horizontal_norm] at h'
  rw [Metric.mem_closedBall,dist_eq_norm] at hd
  constructor
  · apply (mul_le_mul_iff_right₀ ha').mp
    nlinarith [mul_le_mul_of_nonneg_right h₁ (norm_nonneg (displacement C b z))]
  apply (mul_le_mul_iff_right₀ ha).mp
  nlinarith [mul_le_mul_of_nonneg_right h₂ (norm_nonneg (displacement C c z))]

#print axioms balls
#print axioms displacements

end DefinableGradient.Lift.Sample
