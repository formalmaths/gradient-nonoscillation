module

public import DefinableGradient.JetLift
public import DefinableGradient.JetLast

/-! # The derivative of the lift in five blocks -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ProfileJet
open Matrix OMinimal Formula Minimum WithLp

variable (C : Anchored)
variable {w : Point C.m × Point C.k}

/-- Lemma 3.15 (lem:disk-jet, eq:disk:lift), the lift is C² and
the parameter domain of the lift is open. -/
theorem lift_regular :
    IsOpen (C.W ×ˢ C.D) ∧ ContDiffOn ℝ 2 C.ξ (C.W ×ˢ C.D) := by
  have hm : MapsTo Prod.fst (C.W ×ˢ C.D) C.U := fun _ hx ↦ C.baseW.1.1 hx.1
  have ha := (C.width.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp contDiffOn_fst hm
  have hg := (Foot.grad_regular C.toDisk).comp contDiffOn_fst hm
  exact ⟨C.baseW.2.prod (by rw [C.disk]; exact Metric.isOpen_ball),
    (contDiffOn_fst.prodMk (ha.prodMk (hg.prodMk (contDiffOn_snd.prodMk C.foot.1)))).congr
      (fun x hx ↦ (C.lift.2.2 x.1 hx.1 x.2 hx.2).1)⟩

/-- Lemma 3.15(iv) (lem:disk-jet), differentiate the five blocks
before solving for the last one. -/
theorem lift_derivative (hw : w ∈ C.W ×ˢ C.D)
    {S : Mat C.m} (hS : S = jacobian (gradient C.a) w.1) (c : Point C.m) (Z : Point C.k) :
    fderiv ℝ C.ξ w (c, Z) =
      (c, ⟪(C.ξ w).2.2.1,c⟫, toEuclideanLin S c, Z, fderiv ℝ C.b w (c, Z)) := by
  let X := ContinuousLinearMap.fst ℝ (Point C.m) (Point C.k)
  let V := ContinuousLinearMap.snd ℝ (Point C.m) (Point C.k)
  have hn := (lift_regular C).1.mem_nhds hw
  have hn' := C.base.1.mem_nhds (C.baseW.1.1 hw.1)
  have ha := (C.width.1.contDiffAt hn').differentiableAt (by norm_num)
  have hg := ((Foot.grad_regular C.toDisk).contDiffAt hn').differentiableAt (by norm_num)
  have hb := (C.foot.1.contDiffAt hn).differentiableAt (by norm_num)
  have h := X.hasFDerivAt.prodMk
    ((ha.hasFDerivAt.comp w X.hasFDerivAt).prodMk
      ((hg.hasFDerivAt.comp w X.hasFDerivAt).prodMk (V.hasFDerivAt.prodMk hb.hasFDerivAt)))
  have he := h.congr_of_eventuallyEq (f₁ := C.ξ) (by
    filter_upwards [hn] with x hx using (C.lift.2.2 _ hx.1 _ hx.2).1)
  rw [he.fderiv,(C.lift.2.2 _ hw.1 _ hw.2).1,hS,jacobian,LinearEquiv.apply_symm_apply]
  dsimp only
  rw [inner_gradient_left]
  rfl

#print axioms lift_regular
#print axioms lift_derivative

end DefinableGradient.NormalChart.ProfileJet
