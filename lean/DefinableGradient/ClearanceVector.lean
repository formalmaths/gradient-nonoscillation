module

public import DefinableGradient.ClearanceObservation

/-! # All vector observations on a width-scale ball -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Width
open OMinimal Formula Minimum FrameWeighted

variable (C : Width) {q : ℕ+} {E : Set (Point C.m)} {f : Point C.m → Point q}

/-- Lemma 3.8(iv) (lem:clearance), simultaneous estimates for the qm
entries imply the stated operator estimate by the square-root dimension bound. -/
theorem vector_estimate (he : E ∈ C.family) (ho : IsOpen E)
    (hf : ContDiffOn ℝ 1 f E) (hbd : Bornology.IsBounded (f '' E)) (hd : C.S.DefMap E f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ C.family, ∀ z ∈ V, z ∈ E ∧ C.a z * ‖fderiv ℝ f z‖ ≤ ε := by
  have hm : 0 < C.m := C.positiveDim
  have hq := q.pos
  let c := ε / (Real.sqrt C.m * Real.sqrt q.val)
  have hc : 0 < c := by unfold c; positivity
  let e := EuclideanSpace.basisFun (Fin C.m) ℝ
  have step (i : Fin C.m × Fin q) :
      ∃ V ∈ C.family, ∀ z ∈ V, z ∈ E ∧ |C.a z * fderiv ℝ f z (e i.1) i.2| ≤ c := by
    let g (z : Point C.m) := f z i.2
    have hg : ContDiffOn ℝ 1 g E :=
      (EuclideanSpace.proj i.2 : Point q →L[ℝ] ℝ).contDiff.comp_contDiffOn hf
    have hb : Bornology.IsBounded (g '' E) := by
      obtain ⟨K,hK⟩ := isBounded_iff_forall_norm_le.mp hbd
      refine isBounded_iff_forall_norm_le.mpr ⟨K,?_⟩
      rintro _ ⟨z,hz,rfl⟩
      exact (PiLp.norm_apply_le (f z) i.2).trans (hK _ (mem_image_of_mem f hz))
    obtain ⟨V,hv,h⟩ := C.small_entry he ho hg hb (RankAux.coord_def hm hq hd i.2)
      (e.norm_eq_one i.1) hc
    refine ⟨V,hv,?_⟩
    intro z hz
    obtain ⟨hz',hl⟩ := h z hz
    have hdf := (hf.contDiffAt (ho.mem_nhds hz')).differentiableAt one_ne_zero
    rw [← D_coord hdf]
    exact ⟨hz',hl⟩
  obtain ⟨V,hv,h⟩ := C.common step
  refine ⟨_,C.complete_family.inter_mem he hv,?_⟩
  rintro z ⟨hz,hz'⟩
  change Point C.m at z
  have ha := C.width.2.1 z (he.1 hz)
  have hL : ‖C.a z • fderiv ℝ f z‖ ≤ Real.sqrt C.m * (Real.sqrt q.val * c) :=
    op_bound _ hc.le (fun i j ↦ (h z hz' (i,j)).2)
  rw [norm_smul,Real.norm_of_nonneg ha.le,← mul_assoc,
    show Real.sqrt C.m * Real.sqrt q.val * c = ε from mul_div_cancel₀ _ (by positivity)] at hL
  exact ⟨hz,hL⟩

/-- Lemma 3.8(iv) (lem:clearance, eq:clear-observation), triangle inequality
and comparison of the two widths on every closed width-scale ball. -/
theorem observation {R ε : ℝ} (hr : 0 < R) (hε : 0 < ε) (he : E ∈ C.family) (ho : IsOpen E)
    (hf : ContDiffOn ℝ 1 f E) (hbd : Bornology.IsBounded (f '' E)) (hd : C.S.DefMap E f) :
    ∃ V ∈ C.family, ∀ y ∈ V, ∀ z ∈ Metric.closedBall y (R * C.a y), z ∈ E ∧
      |(C.a y)⁻¹ * C.a z - 1| + ‖fderiv ℝ C.a z‖ + C.a y * ‖fderiv ℝ f z‖ ≤ ε := by
  let τ := min (ε/4) (1/2)
  have ht : 0 < τ := by unfold τ; positivity
  obtain ⟨A,ha,ha'⟩ := C.width_control hr ht
  obtain ⟨B,hb,hb'⟩ := C.vector_estimate he ho hf hbd hd (show 0 < ε/4 by positivity)
  obtain ⟨V,hv,hv'⟩ := C.persistence_original R hr B hb
  refine ⟨_,C.complete_family.inter_mem ha hv,?_⟩
  rintro y ⟨hy,hy'⟩ z hz
  change Point C.m at y z
  obtain ⟨_,h₁,h₂⟩ := ha' y hy z hz
  obtain ⟨hz',h₃⟩ := hb' z (hv' y hy' hz)
  have hw := C.width.2.1 y (ha.1 hy)
  have h₄ : |(C.a y)⁻¹ * C.a z - 1| ≤ τ := by
    rw [show (C.a y)⁻¹ * C.a z - 1 = (C.a y)⁻¹ * (C.a z - C.a y) by
      rw [mul_sub,inv_mul_cancel₀ hw.ne'],abs_mul,abs_of_pos (inv_pos.mpr hw),inv_mul_le_iff₀ hw,
      mul_comm]
    exact h₁
  have h₅ : C.a y ≤ 2*C.a z := by
    have h₆ := mul_le_mul_of_nonneg_right (show τ ≤ 1/2 from min_le_right _ _) hw.le
    linarith [(abs_le.mp h₁).1]
  refine ⟨hz',?_⟩
  have h₇ := mul_le_mul_of_nonneg_right h₅ (norm_nonneg (fderiv ℝ f z))
  linarith [show τ ≤ ε/4 from min_le_left _ _]

#print axioms vector_estimate
#print axioms observation

end DefinableGradient.NormalChart.Width
