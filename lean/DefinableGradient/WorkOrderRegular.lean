module

public import DefinableGradient.WorkOrderPositive
public import DefinableGradient.FrameRegular

/-! # Regularity of the work density -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {e : Point C.m × ℝ → ℝ} {σ : Point C.m × ℝ → Point C.k}
  {M : ℝ} {y : Point C.m} {v : ℝ}

open EnergyBands Choice FrameCalc

/-- Theorem 3.32 (nri:tilted:order, eq:work-kernel).
Along a band it is μ² which is smooth by the chain rule, even
when the horizontal derivative term vanishes. -/
theorem mu_square_regular
    (hl : ∀ z ∈ C.V ×ˢ Ioo (0 : ℝ) 1, (z.1, e z) ∈ C.levelsV)
    (hf : ContDiffOn ℝ 2 (fun z ↦ C.f (z.1, e z)) (C.V ×ˢ Ioo (0 : ℝ) 1)) :
    ContDiffOn ℝ 1 (fun z ↦ C.μ (z.1, e z) ^ 2) (C.V ×ˢ Ioo (0 : ℝ) 1) := by
  let D := C.V ×ˢ Ioo (0 : ℝ) 1
  have hs : MapsTo Prod.fst D C.U := fun _ h ↦ (C.family.members _ C.mem.1).1 h.1
  have hE (z) (h : z ∈ D) : (z.1, e z) ∈ C.E := by
    have h' := hl z h
    rw [C.restrictedLevels] at h'
    exact h'.1
  have hq : ContDiffOn ℝ 1 (fun z ↦ C.qstar (z.1, e z)) D :=
    (hf.snd.fst.of_le (by norm_num)).congr fun z hz ↦
      (congrArg (fun t ↦ t.2.1) (C.selected _ (hE z hz))).symm
  have hA : ContDiffOn ℝ 1 (fun z ↦ C.Astar (z.1, e z)) D :=
    (hf.snd.snd.of_le (by norm_num)).congr fun z hz ↦
      (congrArg (fun t ↦ t.2.2) (C.selected _ (hE z hz))).symm
  have ha : ContDiffOn ℝ 1 (fun z ↦ C.a z.1) D :=
    (C.width.1.of_le (by norm_num)).comp contDiffOn_fst hs
  have hi : ContDiffOn ℝ 1 (fun z ↦ (C.G z.1)⁻¹) D :=
    ((contDiffOn_infty.mp (inverse_matrix_smooth C.m) 1).comp
      (C.metric.1.of_le (by norm_num)) (fun y hy ↦ (C.metric.2.2.1 _ hy).2)).comp contDiffOn_fst hs
  have hj : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ C.j z.1) D :=
    (C.rows.1.fderiv_of_isOpen C.mem.2 (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).comp
      contDiffOn_fst (fun _ h ↦ h.1)
  have hx := hj.clm_apply ((chartAction.contDiff.comp_contDiffOn hi).clm_apply hq)
  refine ((hA.norm_sq (𝕜 := ℝ)).add ((ha.pow 2).mul (hx.norm_sq (𝕜 := ℝ)))).congr ?_
  intro z h
  rw [mu_eq C (hl z h),Real.sq_sqrt (by positivity)]
  rfl

/-- Theorem 3.32 (nri:tilted:order, eq:work-kernel).
Take the positive square root and divide the vertical derivative
by the strictly positive product aμ. -/
theorem kernel_regular
    (he : ContDiffOn ℝ 2 e (C.V ×ˢ Ioo 0 1))
    (hl : ∀ z ∈ C.V ×ˢ Ioo (0 : ℝ) 1, (z.1, e z) ∈ C.levelsV)
    (hf : ContDiffOn ℝ 2 (fun z ↦ C.f (z.1, e z)) (C.V ×ˢ Ioo (0 : ℝ) 1))
    (hp : ∀ z ∈ C.V ×ˢ Ioo (0 : ℝ) 1, 0 < C.μ (z.1, e z)) :
    ContDiffOn ℝ 1 (kernel C e) (C.V ×ˢ Ioo 0 1) := by
  let D := C.V ×ˢ Ioo (0 : ℝ) 1
  have hs : MapsTo Prod.fst D C.U := fun _ h ↦ (C.family.members _ C.mem.1).1 h.1
  have ho : IsOpen D := C.mem.2.prod isOpen_Ioo
  have ha : ContDiffOn ℝ 1 (fun z ↦ C.a z.1) D :=
    (C.width.1.of_le (by norm_num)).comp contDiffOn_fst hs
  have hu : ContDiffOn ℝ 1 (fun z ↦ C.μ (z.1, e z)) D :=
    ((mu_square_regular C hl hf).sqrt (fun z hz ↦ (sq_pos_of_pos (hp z hz)).ne')).congr
      (fun z hz ↦ (Real.sqrt_sq (hp z hz).le).symm)
  have hd : ContDiffOn ℝ 1 (fun z ↦ deriv (fun t ↦ e (z.1, t)) z.2) D := by
    have h : ContDiffOn ℝ 1 (fderiv ℝ e) D := he.fderiv_of_isOpen ho (by norm_num)
    refine (h.clm_apply (contDiffOn_const (c := (0,1)))).congr ?_
    rintro ⟨y,v⟩ hz
    exact (EnergyBands.vertical
      ((he.contDiffAt (ho.mem_nhds hz)).differentiableAt (by norm_num))).symm
  exact hd.div (ha.mul hu) (fun z hz ↦
    (mul_pos (C.width.2.1 _ (hs hz)) (hp z hz)).ne')

#print axioms mu_square_regular
#print axioms kernel_regular

end DefinableGradient.Levels.WorkOrder
