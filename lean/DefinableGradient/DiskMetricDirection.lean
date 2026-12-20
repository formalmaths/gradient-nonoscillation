module

public import DefinableGradient.DiskMetricBlocks

/-! # Combining base and disk derivatives -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

/-- Lemma 3.16 (lem:disk-metric, eq:disk:source and eq:disk:pull),
split a product derivative into its two partial derivatives. -/
theorem direction {m k : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Point m × Point k → X} {y : Point m} {z : Point k}
    (hd : DifferentiableAt ℝ F (y, z)) (c : Point m) (Z : Point k) :
    fderiv ℝ F (y, z) (c, Z) = fderiv ℝ (fun x ↦ F (x, z)) y c +
      fderiv ℝ (fun r ↦ F (y, r)) z Z := by
  have h₁ := hd.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk (hasFDerivAt_const z y))
  have h₂ := hd.hasFDerivAt.comp z ((hasFDerivAt_const y z).prodMk (hasFDerivAt_id z))
  let L := fderiv ℝ F (y,z)
  have hY : fderiv ℝ (fun x ↦ F (x,z)) y c = L (c,0) := DFunLike.congr_fun h₁.fderiv _
  have hZ : fderiv ℝ (fun r ↦ F (y,r)) z Z = L (0,Z) := DFunLike.congr_fun h₂.fderiv _
  rw [hY,hZ,← map_add]
  simp [L]

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:source), combine the two
directional bounds by the chain rule for N ∘ b and triangle inequalities. -/
theorem mixed_direction {y} (hy : y ∈ C.W) {z} (hz : z ∈ C.D)
    (c : Point C.m) (Z : Point C.k) {H ε : ℝ}
    (hh : ‖fderiv ℝ (fun x ↦ w C (x, z)) y c‖ +
      ‖fderiv ℝ (fun x ↦ C.N (C.b (x, z))) y c‖ ≤ H)
    (hv : ‖fderiv ℝ (fun r ↦ w C (y, r)) z‖ +
      ‖fderiv ℝ (fun r ↦ C.N (C.b (y, r))) z‖ ≤ ε) :
    ‖fderiv ℝ (w C) (y, z) (c, Z)‖ +
      ‖fderiv ℝ C.N (C.b (y, z)) (tangent C (y, z) c Z)‖ ≤ H + ε * ‖Z‖ := by
  have hx : (y,z) ∈ C.W ×ˢ C.D := ⟨hy,hz⟩
  have hn := (ProfileJet.lift_regular C).1.mem_nhds hx
  have hw := ((smooth C).1.contDiffAt hn).differentiableAt (by norm_num)
  have hb := (C.foot.1.contDiffAt hn).differentiableAt (by norm_num)
  have hN := (C.smoothN.contDiffAt
    (C.base.1.mem_nhds (C.foot.2.1 hx))).differentiableAt (by norm_num)
  have he : fderiv ℝ (C.N ∘ C.b) (y,z) (c,Z) =
      fderiv ℝ C.N (C.b (y,z)) (tangent C (y,z) c Z) :=
    DFunLike.congr_fun (hN.hasFDerivAt.comp (y,z) hb.hasFDerivAt).fderiv _
  rw [← he,direction hw,direction (hN.comp (y,z) hb)]
  refine (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_
  rw [add_add_add_comm]
  refine add_le_add hh ((add_le_add (ContinuousLinearMap.le_opNorm _ _)
    (ContinuousLinearMap.le_opNorm _ _)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hv (norm_nonneg Z)

#print axioms direction
#print axioms mixed_direction

end DefinableGradient.NormalChart.DiskMetric
