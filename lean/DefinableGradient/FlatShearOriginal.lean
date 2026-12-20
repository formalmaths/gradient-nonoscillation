module

public import DefinableGradient.FlatShearOriginalDef
public import DefinableGradient.FlatShearOriginalFlow
public import DefinableGradient.FlatShearOriginalModulus
public import DefinableGradient.FlatShearOriginalCrossings
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.5 (prop:flat-shear), assembly of all eight assertions -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples
open Shear

/-- Proposition 9.5 (prop:flat-shear).
The original argument for the flat metric, including the uniform Hölder estimates,
the obstruction on each annulus, the gradient equation and the transverse zeros. -/
theorem flat_shear_original : FlatShearStatement := by
  intro j e b h hdata 𝓢 hexp F hF ρ _ hρ v hv0 hv M hM a c θ hθ
  rw [hdata.rotation] at hv
  rw [funext hdata.circle] at hθ
  rw [hM, funext hdata.metric]
  refine ⟨Flat.metric_def (Flat.shear_def hexp hρ hv0 hv), ?_,
    Flat.flat_order hρ hv0 hv, fun _ ha ↦ Flat.holder hρ hv0 hv ha,
    Flat.failure hρ hv, fun _ ht ↦ Flat.flow hF hρ hv hθ ht,
    Flat.curve_limit hρ hθ, fun _ ht ↦ Flat.crossings hρ hθ ht⟩
  intro w _
  have hB := (shear_original _ _ _ _ shear_equations (v w)).1
  exact ⟨hB.1, hB.2.1⟩

#print FlatShearStatement
#check @flat_shear_original

#print axioms flat_shear_original

end DefinableGradient.Examples
