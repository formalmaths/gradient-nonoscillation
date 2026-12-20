module

public import DefinableGradient.SphereFieldShape
public import DefinableGradient.FrameRead

/-! # The scalar polar derivative tests on frame entries -/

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

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-speed). The operator
norm is bounded by the Euclidean norm of the flattened matrix. -/
theorem norm_flat (A : Matrix (Fin m) (Fin k) ℝ) : ‖A‖ ≤ ‖flatten A‖ := by
  have h := FrameSmooth.read_frobenius (flatten A)
  have he : FrameSmooth.readMatrix m k (flatten A) = A := unflat_flatten A
  rw [he] at h
  exact (Matrix.l2_opNorm_le_frobenius_norm A).trans h.le

/-- Lemma 4.7 (lem:sphere-field). The first block of the packet as
an observation on the polar domain. -/
def frameBlock (y : Point (C.m + 1)) := flatten (C.N (fstCoord C.m 1 y))

/-- Lemma 4.7 (lem:sphere-field). The derivative of the first
packet block differentiates N only in the base displacement. -/
theorem frame_derivative {y} (hy : y ∈ C.polarDomain) :
    ContDiffOn ℝ 2 (frameBlock C) C.polarDomain ∧
    ∀ v, fderiv ℝ (frameBlock C) y v =
      flatten (fderiv ℝ C.N (fstCoord C.m 1 y) (fstCoord C.m 1 v)) := by
  let B := (ContinuousLinearMap.fst ℝ _ _).comp (unpack C.m 1).toContinuousLinearMap
  let F := FrameSmooth.pack (dim C.m C.k).val C.k.val
  have h := (C.smoothN.contDiffAt (C.base.1.mem_nhds hy.1)).differentiableAt (by norm_num)
  have hN : ContDiffOn ℝ 2 C.N C.U := C.smoothN.of_le (by norm_num)
  exact ⟨F.contDiff.comp_contDiffOn (hN.comp B.contDiff.contDiffOn (fun _ h ↦ h.1)),
    fun v ↦ DFunLike.congr_fun
      (F.hasFDerivAt.comp y (h.hasFDerivAt.comp y B.hasFDerivAt)).fderiv v⟩

/-- Lemma 4.7 (lem:sphere-field). Apply the polar gradient bound
to each bounded definable scalar entry of the frame. -/
theorem small_coordinate (i : Fin ((C.m + C.k.val) * C.k.val)) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ C.polarFamily, ∀ y ∈ V, ∀ b : Point C.m,
      y (Fin.last C.m) * ‖flatten (fderiv ℝ C.N (fstCoord C.m 1 y) b) i‖ ≤ ε * ‖b‖ := by
  let j := fun y ↦ frameBlock C y i
  have ht := (PolarTests.complete C)
  have hU : C.polarDomain ∈ C.polarFamily :=
    ht.supersets _ (radius_member C one_pos) _ (radius_member C one_pos) _ Subset.rfl ht.base
      (fun _ h ↦ h.1.1)
  obtain ⟨x,hx⟩ := ht.member_nonempty hU
  have hc := (frame_derivative C hx).1
  have hn := Nat.succ_pos C.m
  have hd : C.S.DefMap C.polarDomain (frameBlock C) := by
    apply map_of_test
    have h := Nat.add_pos_left hn ((C.m + C.k.val) * C.k.val)
    apply iff_test (((first _ _).mem h hn ht.base).conj
      (InverseGraph.map_test h (Nat.mul_pos (dim C.m C.k).pos C.k.pos) C.frame.2
        ((first C.m 1).lift _) (second _ _)))
    intro z
    exact and_congr_right (fun hy ↦ and_iff_right hy.1)
  have hb : Bornology.IsBounded (j '' C.polarDomain) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨C.H,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    let b := fstCoord C.m 1 y
    rw [Real.norm_eq_abs]
    apply (FrameSmooth.entry_norm (C.N b) i).trans
    have hδ := (C.distance b hy.1).1.1
    have he : 0 ≤ C.δ b * (‖iteratedFDeriv ℝ 2 C.P b‖ + ‖fderiv ℝ C.N b‖) := by positivity
    linarith [C.chartBound b hy.1,norm_nonneg (C.g b),norm_nonneg (C.g b)⁻¹,
      norm_nonneg (fderiv ℝ C.P b)]
  obtain ⟨V,hv,h⟩ := (polar_tests_original C).2.2 _ hU ht.openBase j hb
    (RankAux.coord_def hn (Nat.mul_pos (dim C.m C.k).pos C.k.pos) hd i)
    ((contDiffOn_euclidean.mp hc i).of_le (by norm_num)) ε hε
  refine ⟨V,hv,?_⟩
  intro y hy b
  have hu := hv.1 hy
  let v := concatenate b (0 : Point 1)
  have he : ‖v‖ = ‖b‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),Fourth.norm_cat,norm_zero]
    ring
  have h₁ : ‖y (Fin.last C.m) • fderiv ℝ j y‖ ≤ ε := (h y hu hy).trans_eq (mul_one _)
  have h₂ := ((y (Fin.last C.m) • fderiv ℝ j y).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg v))
  have h₃ := ((hc.contDiffAt (ht.openBase.mem_nhds hu)).differentiableAt (by norm_num))
  have hj : fderiv ℝ j y v = fderiv ℝ (frameBlock C) y v i :=
    DFunLike.congr_fun (((EuclideanSpace.proj i : Point _ →L[ℝ] ℝ).hasFDerivAt.comp y
      h₃.hasFDerivAt).fderiv) v
  have he' : fstCoord C.m 1 v = b := fstCoord_concat _ _
  change ‖y (Fin.last C.m) • (fderiv ℝ j y v)‖ ≤ ε * ‖v‖ at h₂
  rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ y _ from hu.2.le),
    he,hj,(frame_derivative C hu).2,he'] at h₂
  exact h₂

#print axioms norm_flat
#print axioms frameBlock
#print axioms frame_derivative
#print axioms small_coordinate

end DefinableGradient.Polar.Comparison
