module

public import DefinableGradient.JetImplicit

/-! # Dependence of the physical energy on the width jet -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ProfileJet
open Matrix OMinimal Formula Minimum WithLp

variable (C : Anchored)

/-- Lemma 3.15(iv) (lem:disk-jet, eq:disk:data), the physical
admissible set is open by the lift and the placement formula. -/
theorem open_admissible : IsOpen C.𝓞 := by
  have he : C.𝓞 = (C.W ×ˢ C.D) ∩ (placement C.toDisk ∘ C.ξ) ⁻¹' C.Ω := by
    rw [C.admissible]
    ext x
    simp only [mem_inter_iff,mem_preimage,Function.comp_apply]
    exact and_congr_right fun hx ↦ by rw [(lift_data C hx).2.2]
  rw [he]
  exact ((regular C.toDisk).2.continuousOn.comp
    (lift_regular C).2.continuousOn C.lift.1).isOpen_inter_preimage
      (lift_regular C).1 C.flow.openDomain

/-- Lemma 3.15(iv) (lem:disk-jet, eq:disk:data). Compose with the
energy on the open preimage of Ω, using the solved derivative row. -/
theorem data_identity (w) (hw : w ∈ C.𝓞) (S : Mat C.m)
    (hS : S = jacobian (gradient C.a) w.1) :
    C.H w = profile C.toDisk (C.ξ w) ∧ ∀ c Z, fderiv ℝ C.H w (c, Z) =
      fderiv ℝ (profile C.toDisk) (C.ξ w) (C.row (C.ξ w) S c Z) := by
  refine ⟨energy C hw,?_⟩
  have h : C.H =ᶠ[𝓝 w] profile C.toDisk ∘ C.ξ :=
    Filter.eventuallyEq_of_mem ((open_admissible C).mem_nhds hw) (energy C)
  rw [C.admissible] at hw
  have hξ : C.ξ w ∈ C.𝓥 ∩ placement C.toDisk ⁻¹' C.Ω :=
    ⟨C.lift.1 hw.1,by rw [mem_preimage,(lift_data C hw.1).2.2]; exact hw.2⟩
  have hf := regular_profile C.toDisk
  have hd := (hf.2.contDiffAt (hf.1.mem_nhds hξ)).differentiableAt one_ne_zero
  have hg := lift_regular C
  have hx := (hg.2.contDiffAt (hg.1.mem_nhds hw.1)).differentiableAt (by norm_num)
  intro c Z
  rw [h.fderiv_eq,(hd.hasFDerivAt.comp w hx.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply,row_identity C hw.1 hS]

#print axioms open_admissible
#print axioms data_identity

end DefinableGradient.NormalChart.ProfileJet
