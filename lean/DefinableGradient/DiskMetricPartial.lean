module

public import DefinableGradient.DiskMetricVariables

/-! # The two partial derivatives of the chord -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:small-w), both partial
derivatives from the equation a w = P ∘ b − P, then the chain rule
for the frame on the disk slice. -/
theorem chord_derivatives {y} (hy : y ∈ C.W) {z} (hz : z ∈ C.D) :
    C.a y • fderiv ℝ (fun x ↦ w C (x, z)) y =
      (fderiv ℝ C.P (C.b (y, z))).comp (fderiv ℝ (fun x ↦ C.b (x, z)) y) -
        fderiv ℝ C.P y - (fderiv ℝ C.a y).smulRight (w C (y, z)) ∧
    C.a y • fderiv ℝ (fun r ↦ w C (y, r)) z =
      (fderiv ℝ C.P (C.b (y, z))).comp (fderiv ℝ (fun r ↦ C.b (y, r)) z) ∧
    fderiv ℝ (fun r ↦ C.N (C.b (y, r))) z =
      (fderiv ℝ C.N (C.b (y, z))).comp (fderiv ℝ (fun r ↦ C.b (y, r)) z) := by
  have hx : (y,z) ∈ C.W ×ˢ C.D := ⟨hy,hz⟩
  have hn := (ProfileJet.lift_regular C).1.mem_nhds hx
  have h₁ := C.base.1.mem_nhds (C.baseW.1.1 hy)
  have h₂ := C.base.1.mem_nhds (C.foot.2.1 hx)
  have ha := (C.width.1.contDiffAt h₁).differentiableAt (by norm_num)
  have hb := (C.foot.1.contDiffAt hn).differentiableAt (by norm_num)
  have hw := ((smooth C).1.contDiffAt hn).differentiableAt (by norm_num)
  have hp := (Foot.graph_regular C.toDisk).1
  have hp₁ := (hp.contDiffAt h₁).differentiableAt (by norm_num)
  have hp₂ := (hp.contDiffAt h₂).differentiableAt (by norm_num)
  have hN := (C.smoothN.contDiffAt h₂).differentiableAt (by norm_num)
  have hY : DifferentiableAt ℝ (fun x ↦ (x,z)) y :=
    differentiableAt_id.prodMk (differentiableAt_const z)
  have hZ : DifferentiableAt ℝ (fun r ↦ (y,r)) z :=
    (differentiableAt_const y).prodMk differentiableAt_id
  have he (x) (hx : x ∈ C.W ×ˢ C.D) :
      C.a x.1 • w C x = C.P (C.b x) - C.P x.1 := by
    rw [chord_eq C hx,smul_inv_smul₀ (C.width.2.1 _ (C.baseW.1.1 hx.1)).ne']
  refine ⟨?_,?_,(hN.hasFDerivAt.comp z (hb.comp z hZ).hasFDerivAt).fderiv⟩
  · have h := ha.hasFDerivAt.smul (hw.comp y hY).hasFDerivAt
    have h' := (hp₂.hasFDerivAt.comp y (hb.comp y hY).hasFDerivAt).sub hp₁.hasFDerivAt
    apply eq_sub_iff_add_eq.mpr
    refine h.unique (h'.congr_of_eventuallyEq ?_)
    filter_upwards [C.baseW.2.mem_nhds hy] with x hx' using he (x,z) ⟨hx',hz⟩
  · have h := (hw.comp z hZ).hasFDerivAt.const_smul (C.a y)
    have h' := (hp₂.hasFDerivAt.comp z (hb.comp z hZ).hasFDerivAt).sub_const (C.P y)
    refine h.unique (h'.congr_of_eventuallyEq ?_)
    have ho : IsOpen C.D := by rw [C.disk]; exact Metric.isOpen_ball
    filter_upwards [ho.mem_nhds hz] with r hr using he (y,r) ⟨hy,hr⟩

#print axioms chord_derivatives

end DefinableGradient.NormalChart.DiskMetric
