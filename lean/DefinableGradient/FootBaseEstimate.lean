module

public import DefinableGradient.FootOperators
public import DefinableGradient.FootExpand
public import DefinableGradient.FootChordControl

/-! # The base derivative of the residual at a point -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)

variable {y s : Point C.m} {z : Point C.k}

/-- Lemma 3.13 (nri:glorder:dual), combine the weighted
product estimates at a single point with the derivative of the shifted chord. -/
theorem base_estimate
    (hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y, z, u) = (y, C.a y, gradient C.a y, z, u))
    (hy : y ∈ base C) (hz : z ∈ enlarged C) (hs : s ∈ closedUnit C)
    {H B t : ℝ} (ht : t ≤ 1) (hp : ‖fderiv ℝ C.P y‖ ≤ H) (hm : ‖C.M (C.P y)‖ ≤ H)
    (hw : ‖chord C ι ((y, z), s)‖ ≤ B)
    (hd : ‖fderiv ℝ C.P (shift C y s) - fderiv ℝ C.P y‖ ≤ t)
    (ha : ‖gradient C.a y‖ ≤ t)
    (h₁ : C.a y * ‖fderiv ℝ (fderiv ℝ C.P) y‖ ≤ t)
    (h₂ : C.a y * ‖fderiv ℝ C.𝓜 y‖ ≤ t)
    (h₃ : C.a y * ‖fderiv ℝ (gradient C.a) y‖ ≤ t) :
    C.a y * ‖fderiv ℝ (fun x ↦ residual C ι ((x, z), s)) y‖ ≤
      (H * (H * (1 + (H + 1) + B) + B) + H * B + (1 + (C.K + 2) ^ 2 + B * (H * B)) +
        B * (H * (1 + (H + 1) + B) + B) + (1 + (H + 1) + B) * (H * B)) * t := by
  have h₀ := C.base.1.mem_nhds hy.1
  have hpos := C.width.2.1 y hy.1
  have hs' : s ∈ displacements C := Metric.closedBall_subset_ball one_lt_two hs
  let w := fun x ↦ chord C ι ((x,z),s)
  have hw' : DifferentiableAt ℝ w y :=
    (((regular C ι hi).2.contDiffAt ((open_box C).mem_nhds
      (show ((y,z),s) ∈ box C from ⟨⟨hy,hz⟩,hs'⟩))).differentiableAt (by norm_num)).comp
      (f := fun x ↦ ((x,z),s)) y
      ((differentiableAt_id.prodMk (differentiableAt_const z)).prodMk (differentiableAt_const s))
  have hw₁ := chord_control C ι hi hy hz hs ht
    (by rwa [gradient,LinearIsometryEquiv.norm_map] at ha) hp hd hw
  obtain ⟨L,hL,hJ⟩ := tangent_transpose C.m (dim C.m C.k)
  have hj : ContDiffOn ℝ 2 (fderiv ℝ C.P) C.U :=
    (graph_regular C).1.fderiv_of_isOpen C.base.1 (by norm_num)
  obtain ⟨hj',hj₁⟩ := linear_bound L hL
    ((hj.contDiffAt h₀).differentiableAt (by norm_num)) hpos.le h₁
  have he : C.𝓜 =ᶠ[𝓝 y] (C.M ∘ C.P) := Filter.eventuallyEq_of_mem h₀ C.frozen
  rw [he.fderiv_eq] at h₂
  have hM (A : Mat (dim C.m C.k)) : ‖chartAction A‖ = ‖A‖ := by rw [l2_opNorm_def]; rfl
  obtain ⟨hm',hm₁⟩ := linear_bound chartAction hM
    ((C.smoothM.contDiffAt h₀).differentiableAt (by norm_num)) hpos.le h₂
  have hp' := ((grad_regular C).contDiffAt h₀).differentiableAt (by norm_num)
  have hz' : ‖z‖ < C.K + 2 := by simpa only [enlarged,Metric.mem_ball,dist_zero_right] using hz
  have h := expanded_bound hj' hm' hw' hp' hpos hz'.le ((hL _).trans_le hp)
    ((hM _).trans_le hm) hw (ha.trans ht) hj₁ hm₁ hw₁ h₃
  refine le_trans (le_of_eq (congrArg (fun D ↦ C.a y * ‖D‖) ?_)) h
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(domain C).2.1.mem_nhds hy] with x hx
  simp only [Function.comp_apply,hJ]
  exact (equations C ι hi (p := ((x,z),s)) ⟨⟨hx,hz⟩,hs'⟩).2

#print axioms base_estimate

end DefinableGradient.NormalChart.Foot
