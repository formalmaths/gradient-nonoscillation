module

public import DefinableGradient.HolderOriginalRegular
public import DefinableGradient.HolderOriginalModulus
public import DefinableGradient.HolderOriginalTest
public import DefinableGradient.HolderOriginalCurve
public import DefinableGradient.HolderOriginalOrbit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.4 (nri:holderexample), the ten conclusions -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

/-- Proposition 9.4 (nri:holderexample).
All ten conclusions. The projection in (i) uses the case of
Tarski–Seidenberg proved in polynomial_projection. The shear
estimates and inverse are those of the original proof of 9.3. -/
theorem holder_original : HolderExampleStatement := by
  intro j e b h data k hk α hα F hF v hv0 hv M hM a c θ hθ
  rw [data.rotation] at hv
  rw [funext data.circle] at hθ
  rw [hM,funext data.metric]
  have hpos : MetricValues univ (B ∘ v) := by
    intro w _
    have hb := (shear_original j e b h data (v w)).1
    rw [data.metric] at hb
    exact ⟨hb.1,hb.2.1⟩
  exact ⟨⟨power_semialgebraic hk hv0 hv,power_analytic hv⟩,hpos,power_hessian hF,
    power_order hk hv0 hv,power_modulus hk hα hv0 hv,power_failure hk hv,
    fun _ ht ↦ power_flow hθ hk hF hv ht,power_limit hθ hk,power_length hθ hk,
    fun _ hT ↦ power_crossings hθ hT⟩

#print HolderExampleStatement
#check @holder_original
#print axioms holder_original

end DefinableGradient.Examples
