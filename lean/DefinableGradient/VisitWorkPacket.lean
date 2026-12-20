module

public import DefinableGradient.VisitWorkField

/-! # Control of the two field rows on the observation domain -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.DiskWork
open Matrix OMinimal Formula Minimum Time NormalChart

variable (C : DiskVisits) {p : ℕ+} {O U E : Set (Point C.m)}
  {φ : Point C.m → Point p}

/-- Lemma 3.41 (lem:s3-work, eq:s3-field-rows). Use the first
conclusion of 3.17 with the actual inverse velocity on the closed disk. -/
theorem field_rows :
    ∃ n : ℕ+, ∃ κ : ℝ, 1 ≤ κ ∧ ∃ B ∈ C.family, IsOpen B ∧ ∃ χ : Point C.m → Point n,
    Bornology.IsBounded (χ '' B) ∧ C.S.DefMap B χ ∧ ContDiffOn ℝ 2 χ B ∧ B ⊆ C.W ∧
    ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ V ∈ C.family, V ⊆ B ∧
    ∀ v ∈ V, ∀ z ∈ C.Sdisk, (v,z) ∈ C.𝓞 →
      max ‖(pulled C (v,z)).1 +
        toEuclideanLin (C.G v)⁻¹ (gradient (fun u ↦ C.H (u,z)) v)‖
        ‖C.a v • (pulled C (v,z)).2 + vertical C (v,z)‖ ≤
      ε * ‖vertical C (v,z)‖ + κ * C.a v * ‖fderiv ℝ χ v (pulled C (v,z)).1‖ := by
  obtain ⟨n,κ,hκ,B,hB,ho,χ,hb,hd,hc,hs,h⟩ :=
    disk_rows_original C.toAnchored (vertical C) (fun _ _ ↦ rfl)
  refine ⟨n,κ,hκ,B,hB,ho,χ,hb,hd,hc,hs,?_⟩
  intro ε hε
  obtain ⟨V,hV,hsub,hv⟩ := h ε hε
  refine ⟨V,hV,hsub,?_⟩
  intro v hy z hz hm
  have hD : z ∈ C.D := by
    rw [C.disk]
    rw [C.closedDisk] at hz
    exact Metric.closedBall_subset_ball (lt_add_one _) hz
  have hX := (pulled_iff C (w := (v,z)) ⟨hs (hsub hy),hD⟩ (pulled C (v,z))).mp rfl
  exact max_le_iff.mpr ((hv v hy _).1 z hD _ hm hX)

/-- Lemma 3.41 (lem:s3-work, eq:s3-packet-rows). Concatenate the given
observation after χ on the common domain. Both derivative controls
have constant one. -/
theorem packet (hO : O ∈ C.family) (ho : IsOpen O) (hc : ContDiffOn ℝ 2 φ O)
    (hb : Bornology.IsBounded (φ '' O)) (hd : C.S.DefMap O φ) :
    ∃ n : ℕ+, ∃ κ : ℝ, 1 ≤ κ ∧ ∃ U ∈ C.family, IsOpen U ∧ U ⊆ C.W ∩ O ∧
    ∃ ψ : Point C.m → Point n, ContDiffOn ℝ 2 ψ U ∧ Bornology.IsBounded (ψ '' U) ∧
      C.S.DefMap U ψ ∧ (∀ v ∈ U, ∀ c, ‖fderiv ℝ φ v c‖ ≤ ‖fderiv ℝ ψ v c‖) ∧
      ∀ τ : ℝ, 0 < τ → ∃ V ∈ C.family, V ⊆ U ∧
    ∀ v ∈ V, ∀ z ∈ C.Sdisk, (v,z) ∈ C.𝓞 →
      max ‖(pulled C (v,z)).1 +
        toEuclideanLin (C.G v)⁻¹ (gradient (fun u ↦ C.H (u,z)) v)‖
        ‖C.a v • (pulled C (v,z)).2 + vertical C (v,z)‖ ≤
      τ * ‖vertical C (v,z)‖ + κ * C.a v * ‖fderiv ℝ ψ v (pulled C (v,z)).1‖ := by
  obtain ⟨n,κ,hκ,B,hB,hbo,χ,hb',hd',hc',hs,h⟩ := field_rows C
  let U := B ∩ O
  let ψ := fun v ↦ concatenate (χ v) (φ v)
  have hU := C.toWidth.complete_family.inter_mem hB hO
  obtain ⟨h₁,h₂,h₃⟩ := DiskMetric.concat_data C.positiveDim (E := U) (f := χ) (g := φ)
    ⟨hb'.subset (image_mono inter_subset_left),
      C.S.defMap_subset C.positiveDim n.pos hd' hU.2.1 inter_subset_left,hc'.mono inter_subset_left⟩
    ⟨hb.subset (image_mono inter_subset_right),
      C.S.defMap_subset C.positiveDim p.pos hd hU.2.1 inter_subset_right,hc.mono inter_subset_right⟩
  have hder (v) (hv : v ∈ U) (c : Point C.m) :=
    DiskMetric.concat_derivative
      ((hc'.contDiffAt (hbo.mem_nhds hv.1)).differentiableAt (by norm_num))
      ((hc.contDiffAt (ho.mem_nhds hv.2)).differentiableAt (by norm_num)) c
  refine ⟨⟨_,Nat.add_pos_left n.pos p.val⟩,κ,hκ,U,hU,hbo.inter ho,
    fun _ hv ↦ ⟨hs hv.1,hv.2⟩,ψ,h₃,h₁,h₂,fun v hv c ↦ (hder v hv c).2,?_⟩
  intro τ ht
  obtain ⟨V,hV,hsub,hv⟩ := h (min τ (1/2))
    ⟨lt_min ht (by norm_num),(min_le_right _ _).trans_lt (by norm_num)⟩
  refine ⟨_,C.toWidth.complete_family.inter_mem hV hO,
    fun _ hx ↦ ⟨hsub hx.1,hx.2⟩,?_⟩
  intro v hy z hz hm
  exact (hv v hy.1 z hz hm).trans (add_le_add
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hder v ⟨hsub hy.1,hy.2⟩ _).1
      (mul_nonneg (zero_le_one.trans hκ) (C.width.2.1 _ (hO.1 hy.2)).le)))

#print axioms field_rows
#print axioms packet

end DefinableGradient.Visits.DiskWork
