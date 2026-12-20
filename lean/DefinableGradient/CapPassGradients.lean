module

public import DefinableGradient.CapPassLabels

/-! # Continuity of the two polar gradients on the sphere -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Passage
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : ComparisonData) {y : Point (D.C.m + 1)} {r a b c : ℝ}
local notation "μ" => D.C.m + 1
local notation "κ₀" => D.C.k.val
local notation "V₀" => D.vEnd r y
local notation "P₀" => D.pEnd r y
local notation "t₀" => D.L.a y
local notation "L₀" => toEuclideanLin (D.R y)
local notation "R₀" => jacobian (D.σEnd r) y
local notation "Δ₀" => D.diff (D.E r)
local notation "ε₀" => (1 - 2 * r / D.radius)

/-- Lemma 5.15 (nri:cap:end, eq:sphere-gradients).
The two partial gradients are continuous on the open disk. On the
sphere the angular gradient is projected onto the tangent space. -/
theorem gradients :
    ContinuousOn D.L.q (sphere D.C) ∧ ContinuousOn D.L.p (sphere D.C) := by
  have hf := (Comparison.potential D.C D.L).1
  have ho := (Comparison.disk_open D.C).2
  have hc := hf.continuousOn_fderiv_of_isOpen ho le_rfl
  have hd (x) (hx : x ∈ disk D.C) :=
    ((hf.contDiffAt (ho.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hY : ContinuousOn (fun x : Point μ × Point κ₀ ↦
      gradient (fun y ↦ D.L.f (y,x.2)) x.1) (disk D.C) := by
    have hh := (InnerProductSpace.toDual ℝ (Point μ)).symm.continuous.comp_continuousOn
      (hc.clm_comp (continuousOn_const (c := ContinuousLinearMap.inl ℝ (Point μ) (Point κ₀))))
    apply hh.congr
    rintro ⟨y,z⟩ hx
    have hj : HasFDerivAt (fun a ↦ (a,z)) (ContinuousLinearMap.inl ℝ (Point μ) (Point κ₀)) y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const z y)
    change gradient (D.L.f ∘ (fun a ↦ (a,z))) y = _
    rw [gradient,((hd _ hx).comp y hj).fderiv]
    rfl
  have hZ : ContinuousOn (fun x : Point μ × Point κ₀ ↦
      gradient (fun z ↦ D.L.f (x.1,z)) x.2) (disk D.C) := by
    have hh := (InnerProductSpace.toDual ℝ (Point κ₀)).symm.continuous.comp_continuousOn
      (hc.clm_comp (continuousOn_const (c := ContinuousLinearMap.inr ℝ (Point μ) (Point κ₀))))
    apply hh.congr
    rintro ⟨y,z⟩ hx
    have hj : HasFDerivAt (fun a ↦ (y,a)) (ContinuousLinearMap.inr ℝ (Point μ) (Point κ₀)) z :=
      (hasFDerivAt_const y z).prodMk (hasFDerivAt_id z)
    change gradient (D.L.f ∘ (fun a ↦ (y,a))) z = _
    rw [gradient,((hd _ hx).comp z hj).fderiv]
    rfl
  have hs : sphere D.C ⊆ disk D.C := fun _ h ↦ h.1
  have hz : ContinuousOn (@Prod.snd (Point μ) (Point κ₀)) (disk D.C) :=
    continuous_snd.continuousOn
  exact ⟨(hY.mono hs).congr fun _ h ↦ (D.L.gradients _ h).1,
    ((hZ.sub ((hz.inner (𝕜 := ℝ) hZ).smul hz)).mono hs).congr
      fun _ h ↦ (D.L.gradients _ h).2⟩

#print axioms gradients

end DefinableGradient.Bands.Passage
