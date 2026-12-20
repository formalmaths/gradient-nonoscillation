module

public import DefinableGradient.DiskMetricNormalized

/-! # The lifted derivative in the prescribed split coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

/-- Lemma 3.16 (lem:disk-metric, eq:disk:lift), action of a pair
Jacobian with the base columns first. -/
theorem pair_action {m k d : ℕ} {f : Point m × Point k → Point d} {y z}
    (hd : DifferentiableAt ℝ f (y, z)) (c : Point m) (Z : Point k) :
    toEuclideanLin (pairJac f y z) (concatenate c Z) = fderiv ℝ f (y, z) (c, Z) := by
  change toEuclideanLin (NormalChart.columns (jacobian _ _) (jacobian _ _)) _ = _
  rw [columns_action,direction hd]
  simp only [jacobian,LinearEquiv.apply_symm_apply,ContinuousLinearMap.coe_coe]

variable (C : Anchored) {y : Point C.m} {z : Point C.k}

/-- Lemma 3.16 (lem:disk-metric), Dθ in the original ordered coordinates. -/
def T (y : Point C.m) (z : Point C.k) :=
  pairJac (fun x ↦ concatenate (C.θ x).1 (C.θ x).2) y z

/-- Lemma 3.16 (lem:disk-metric, eq:disk:lift), differentiate θ on the
product, including the width derivative in the second coordinate. -/
theorem theta_derivative (hy : y ∈ C.W) (hz : z ∈ C.D) :
    DifferentiableAt ℝ C.θ (y, z) ∧ ∀ c Z,
    fderiv ℝ C.θ (y, z) (c, Z) = (tangent C (y, z) c Z, normal C (y, z) c Z) := by
  have hn := (ProfileJet.lift_regular C).1.mem_nhds (show (y,z) ∈ C.W ×ˢ C.D from ⟨hy,hz⟩)
  have hb := (C.foot.1.contDiffAt hn).differentiableAt (by norm_num)
  have ha := (C.width.1.contDiffAt
    (C.base.1.mem_nhds (C.baseW.1.1 hy))).differentiableAt (by norm_num)
  have hv := (ha.hasFDerivAt.comp (y,z) (hasFDerivAt_fst)).smul hasFDerivAt_snd
  have hh := (hb.hasFDerivAt.prodMk hv).congr_of_eventuallyEq (f₁ := C.θ) (by
    filter_upwards [hn] with x hx using (C.lift.2.2 _ hx.1 _ hx.2).2)
  refine ⟨hh.differentiableAt,fun c Z ↦ ?_⟩
  rw [hh.fderiv]
  rfl

/-- Lemma 3.16 (lem:disk-metric, eq:disk:lift), the matrix Dθ acts
by the two derivative components 𝔱 and 𝔷. -/
theorem T_action (hy : y ∈ C.W) (hz : z ∈ C.D) (c : Point C.m) (Z : Point C.k) :
    toEuclideanLin (T C y z) (concatenate c Z) =
      concatenate (tangent C (y, z) c Z) (normal C (y, z) c Z) := by
  obtain ⟨hd,h⟩ := theta_derivative C hy hz
  let L := (unpack C.m C.k.val).symm.toContinuousLinearMap
  have ht := L.hasFDerivAt.comp (y,z) hd.hasFDerivAt
  change toEuclideanLin (pairJac (L ∘ C.θ) y z) _ = _
  rw [pair_action ht.differentiableAt,ht.fderiv,ContinuousLinearMap.comp_apply,h]
  rfl

#print axioms pair_action
#print axioms T
#print axioms theta_derivative
#print axioms T_action

end DefinableGradient.NormalChart.DiskMetric
