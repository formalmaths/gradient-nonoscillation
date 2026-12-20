module

public import DefinableGradient.DiskMetricProduct

/-! # Differentiating the identities in the disk variable -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored) {y : Point C.m} {z : Point C.k}

/-- Lemma 3.16 (lem:disk-metric), differentiate both identities in
eq:disk:orthogonal with y fixed. The derivative of 𝒜 in this slice is zero. -/
theorem vertical_derivatives (hy : y ∈ C.W) (hz : z ∈ C.D) (Z : Point C.k) :
    let Dw := fderiv ℝ (fun r ↦ w C (y, r)) z Z
    let Dv := fderiv ℝ (fun r ↦ v C (y, r)) z Z
    let Dγ := fderiv ℝ (fun r ↦ gamma C (y, r)) z Z
    toEuclideanLin (jacobian C.P y)ᵀ (toEuclideanLin (C.M (C.P y)) Dw) =
      Dγ • gradient C.a y ∧ ⟪v C (y,z),toEuclideanLin (A C y) Dv⟫ = -Dγ := by
  have hx : (y,z) ∈ C.W ×ˢ C.D := ⟨hy,hz⟩
  have hn := (ProfileJet.lift_regular C).1.mem_nhds hx
  have ho : IsOpen C.D := by rw [C.disk]; exact Metric.isOpen_ball
  have hZ : DifferentiableAt ℝ (fun r ↦ (y,r)) z :=
    (differentiableAt_const y).prodMk differentiableAt_id
  have hw : DifferentiableAt ℝ (fun r ↦ w C (y,r)) z :=
    (((smooth C).1.contDiffAt hn).differentiableAt (by norm_num)).comp z hZ
  have hv : DifferentiableAt ℝ (fun r ↦ v C (y,r)) z :=
    (((lifted_regular C).2.contDiffAt hn).differentiableAt (by norm_num)).comp z hZ
  have hg : DifferentiableAt ℝ (fun r ↦ gamma C (y,r)) z :=
    (((lifted_regular C).1.contDiffAt hn).differentiableAt (by norm_num)).comp z hZ
  constructor
  · have hm := (chartAction (C.M (C.P y))).hasFDerivAt.comp z hw.hasFDerivAt
    have ht := (chartAction (jacobian C.P y)ᵀ).hasFDerivAt.comp z hm
    have hd := ht.unique ((hg.hasFDerivAt.smul_const (gradient C.a y)).congr_of_eventuallyEq (by
      filter_upwards [ho.mem_nhds hz] with r hr using (branch C hy hr).1))
    exact DFunLike.congr_fun hd Z
  · have hm := (chartAction (A C y)).hasFDerivAt.comp z hv.hasFDerivAt
    have ht := hv.hasFDerivAt.inner ℝ hm
    have hd := ht.unique (((hg.hasFDerivAt.const_mul 2).const_sub 1).congr_of_eventuallyEq (by
      filter_upwards [ho.mem_nhds hz] with r hr using energy C hy hr))
    have h := DFunLike.congr_fun hd Z
    rw [ContinuousLinearMap.comp_apply,fderivInnerCLM_apply] at h
    let D := fderiv ℝ (fun r ↦ v C (y,r)) z Z
    let g := fderiv ℝ (fun r ↦ gamma C (y,r)) z Z
    change ⟪v C (y,z),toEuclideanLin (A C y) D⟫ +
      ⟪D,toEuclideanLin (A C y) (v C (y,z))⟫ = -(2 * g) at h
    rw [A_symm C (C.baseW.1.1 hy) D] at h
    change ⟪v C (y,z),toEuclideanLin (A C y) D⟫ = -g
    linarith only [h]

#print axioms vertical_derivatives

end DefinableGradient.NormalChart.DiskMetric
