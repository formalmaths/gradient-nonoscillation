module

public import DefinableGradient.FootSides

/-! # The enlarged tube at fixed physical displacement -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ψ : Point C.m × Point C.k → Point C.m)

/-- Lemma 3.13 (nri:glorder:dual), the rescaled disk test for the
domain of l. -/
theorem rescale_mem {y} (hy : y ∈ C.U) {v : Point C.k} {L : ℝ}
    (hv : ‖v‖ < L * C.a y) : (C.a y)⁻¹ • v ∈ Metric.ball 0 L := by
  have ha := C.width.2.1 _ hy
  rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,
    inv_mul_lt_iff₀ ha,mul_comm]
  exact hv

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:jacobian), l is C² on Y. -/
theorem ell_regular {W} (hw : W ⊆ C.U)
    (hc : ContDiffOn ℝ 2 ψ (W ×ˢ enlarged C)) :
    ContDiffOn ℝ 2 (ell C ψ) (tube C W) := by
  have hm : MapsTo Prod.fst (tube C W) C.U := fun _ hx ↦ hw hx.1
  have ha := (C.width.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp contDiffOn_fst hm
  have hg := (ha.inv (fun x hx ↦ (C.width.2.1 _ (hm hx)).ne')).smul contDiffOn_snd
  exact (phi_regular C ψ hw hc).comp (contDiffOn_fst.prodMk hg)
    fun _ hx ↦ ⟨hx.1,rescale_mem C (hm hx) hx.2⟩

/-- Lemma 3.13 (nri:glorder:dual), the strict displacement and derivative
bounds at a fixed physical normal vector v. -/
theorem ell_bounds
    {W : Set (Point C.m)} (hw : W ⊆ C.U) (ho : IsOpen W)
    (hc : ContDiffOn ℝ 2 ψ (W ×ˢ enlarged C))
    {Y} (hs : Y ⊆ W)
    (hf : ∀ y ∈ Y, ∀ z ∈ enlarged C,
      ‖phi C ψ (y, z) - y‖ < C.a y / 16 ∧
      ‖fderiv ℝ (fun x ↦ ell C ψ (x, C.a y • z)) y - ContinuousLinearMap.id ℝ _‖ < 1 / 2 ∧
      |1 - C.a y * (C.a (phi C ψ (y, z)))⁻¹| < 1 / 4)
    {y} (hy : y ∈ Y) {v : Point C.k} (hv : ‖v‖ < (C.K + 2) * C.a y) :
    ‖y - ell C ψ (y, v)‖ < C.a y / 16 ∧
    DifferentiableAt ℝ (fun x ↦ ell C ψ (x, v)) y ∧
    ‖ContinuousLinearMap.id ℝ _ - fderiv ℝ (fun x ↦ ell C ψ (x, v)) y‖ ≤ 1/2 := by
  have hu := hw (hs hy)
  have h := hf y hy _ (rescale_mem C hu hv)
  rw [smul_inv_smul₀ (C.width.2.1 _ hu).ne'] at h
  rw [norm_sub_rev,norm_sub_rev (ContinuousLinearMap.id ℝ _)]
  refine ⟨h.1,?_,h.2.1.le⟩
  have ha := C.width.1.continuousOn.continuousAt (C.base.1.mem_nhds hu)
  have hn : tube C W ∈ 𝓝 (y,v) := by
    have h₁ := continuousAt_fst (p := (y,v)) (ho.mem_nhds (hs hy))
    have h₂ : ContinuousAt (fun x : Point C.m × Point C.k ↦ (C.K + 2) * C.a x.1) (y,v) :=
      continuousAt_const.mul (ha.comp continuousAt_fst)
    have h₃ := (continuousAt_snd (p := (y,v))).norm.eventually_lt h₂ hv
    filter_upwards [h₁,h₃] with x hx hx' using ⟨hx,hx'⟩
  have he := ((ell_regular C ψ hw hc).contDiffAt hn).differentiableAt (by norm_num)
  exact he.comp (f := fun x ↦ (x,v)) _ (differentiableAt_id.prodMk (differentiableAt_const v))

#print axioms rescale_mem
#print axioms ell_regular
#print axioms ell_bounds

end DefinableGradient.NormalChart.Foot
