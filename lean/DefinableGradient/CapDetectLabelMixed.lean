module

public import DefinableGradient.CapDetectKoszul

/-! # The mixed label derivative in the polar cylinder -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Detection
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar WithLp InnerProductSpace
variable (D : HessianData) {y : Point (D.C.m + 1)} {s : ℝ} {j : Fin (D.C.m + 1)}
local notation "m₀" => D.C.m + 1
local notation "G₀" => D.L.gbar y
local notation "g₀" => toEuclideanLin (D.L.gbar y)
local notation "t₀" => D.L.a y
local notation "γ₀" => deriv (fun r ↦ D.F (y,r)) s
local notation "ζ₀" => D.φ j y s
local notation "w₀" => D.trial y s
local notation "e₀" => (EuclideanSpace.single (Fin.last D.C.m) (1 : ℝ) : Point m₀)
local notation "H₀" => toEuclideanLin (D.R y)ᵀ (EuclideanSpace.single j 1)
local notation "u₀" => toEuclideanLin G₀⁻¹ (toEuclideanLin (D.R y)ᵀ (EuclideanSpace.single j 1))
local notation "v₀" => (D.φ j y s)⁻¹ • (toEuclideanLin G₀⁻¹
  (toEuclideanLin (D.R y)ᵀ (EuclideanSpace.single j 1)))
local notation "d₀" => fderiv ℝ (fun x ↦ D.F (x,s)) y e₀
local notation "Hj" => Lift.row D.R j y
local notation "∇H" => dualRow D.L.gbar D.R j y
local notation "Γ₀" => Lift.correction D.L.gbar y
local notation "F₀" => (fun x ↦ D.F (x,s))
local notation "h₀" => hessian D.L.gbar (fun x ↦ D.F (x,s)) y
local notation "dg" => fderiv ℝ D.L.gbar y

/-- Lemma 5.18 (nri:detect, eq:cap-row-label-derivative).
The full energy function is C² at every point of the open cylinder. -/
theorem label_smooth (hy : y ∈ D.O) (hs : s ∈ Ioo 0 D.radius) :
    ContDiffAt ℝ 2 D.F (y,s) :=
  D.regular.1.contDiffAt ((D.base.2.1.prod isOpen_Ioo).mem_nhds
    (show (y,s) ∈ D.O ×ˢ Ioo 0 D.radius from ⟨hy,hs⟩))

/-- Lemma 5.18 (nri:detect, eq:cap-row-label-derivative).
Schwarz's theorem for the base direction v and the unit label direction. -/
theorem mixed_partials (hy : y ∈ D.O) (hs : s ∈ Ioo 0 D.radius) (v : Point m₀) :
    HasDerivAt (fun r ↦ fderiv ℝ (fun z ↦ D.F (z,r)) y v)
      (fderiv ℝ (fun z ↦ deriv (fun r ↦ D.F (z,r)) s) y v) s := by
  have hf := label_smooth D hy hs
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let d := fderiv ℝ (fderiv ℝ D.F) (y,s)
  have heval (p : Point m₀ × ℝ) :
      HasFDerivAt (fun x ↦ fderiv ℝ D.F x p) (d.flip p) (y,s) := by
    simpa only [ContinuousLinearMap.comp_zero,zero_add] using
      hd.hasFDerivAt.clm_apply (hasFDerivAt_const p (y,s))
  have hleft := (heval (v,0)).comp_hasDerivAt s
    ((hasDerivAt_const s y).prodMk (hasDerivAt_id' s))
  have hright := (heval (0,1)).comp y ((hasFDerivAt_id y).prodMk (hasFDerivAt_const s y))
  have h' : (fun z ↦ deriv (fun r ↦ D.F (z,r)) s) =ᶠ[𝓝 y]
      (fun z ↦ fderiv ℝ D.F (z,s) (0,1)) :=
    (D.base.2.1.eventually_mem hy).mono fun z hz ↦
      (Levels.EnergyBands.vertical ((label_smooth D hz hs).differentiableAt (by norm_num))).symm
  rw [(hright.congr_of_eventuallyEq h').fderiv]
  change HasDerivAt _ (fderiv ℝ (fderiv ℝ D.F) (y,s) (v,0) (0,1)) s
  rw [(hf.isSymmSndFDerivAt (by norm_num)).eq (v,0) (0,1)]
  exact hleft.congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem hs).mono fun r hr ↦
    (Levels.EnergyBands.at_fixed ((label_smooth D hy hr).differentiableAt (by norm_num)) v).symm)

#print axioms label_smooth
#print axioms mixed_partials

end DefinableGradient.Bands.Detection
