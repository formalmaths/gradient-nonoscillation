module

public import DefinableGradient.ReturnExclusionWork

/-! # The visits to the unit disk over the chosen width -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Return

open WidthVisits

/-- Proposition 6.8 (prop:return, eq:return-chart). Transport the
anchored chart along the identification of its underlying disk,
retaining the specified width as the actual first record field. -/
def fixed_anchor (A : Anchored) {D : Disk} (h : A.toDisk = D) : Anchored :=
  { toDisk := D
    W := by subst D; exact A.W
    baseW := by subst D; exact A.baseW
    b := by subst D; exact A.b
    foot := by subst D; exact A.foot
    ξ := by subst D; exact A.ξ
    θ := by subst D; exact A.θ
    lift := by subst D; exact A.lift
    branch := by subst D; exact A.branch
    Λ := by subst D; exact A.Λ
    physical := by subst D; exact A.physical
    inj := by subst D; exact A.inj
    images := by subst D; exact A.images
    invθ := by subst D; exact A.invθ
    invΛ := by subst D; exact A.invΛ
    inverse := by subst D; exact A.inverse
    bounded := by subst D; exact A.bounded
    anchor := by subst D; exact A.anchor
    cover := by subst D; exact A.cover
    transfer := by subst D; exact A.transfer
    𝓞 := by subst D; exact A.𝓞
    admissible := by subst D; exact A.admissible
    H := by subst D; exact A.H
    energy := by subst D; exact A.energy
    I := by subst D; exact A.I
    interval := by subst D; exact A.interval
    ζ := by subst D; exact A.ζ
    radial := by subst D; exact A.radial }

/-- Proposition 6.8 (prop:return, eq:return-chart). The reindexed
anchor is exactly the same anchor, including its inverse maps. -/
theorem fixed_anchor_eq (A : Anchored) {D : Disk} (h : A.toDisk = D) :
    fixed_anchor A h = A := by
  subst D
  rfl

/-- Proposition 6.8 (prop:return, eq:return-disk-range). Use the
actual inverse images of the anchored disk over the fixed width. -/
abbrev unitVisits {D : Width} (A : Anchored) (h : A.toDisk = unitDisk D) :=
  diskVisits (fixed_anchor A h)

/-- Proposition 6.8 (prop:return, eq:return-chart, eq:return-slice
and eq:return-disk-range). Choose one disk of radius one for the
chart and the work test. Keep the closed ball, angular identity,
regularity and definability for later uses of the same disk. -/
theorem unit_visits (D : Width) :
    ∃ A : Anchored, ∃ h : A.toDisk = unitDisk D,
    let V := unitVisits A h
    V.K = 1 ∧ (∀ x ∈ V.W, Metric.closedBall x (V.a x) ⊆ V.U) ∧
    (∀ y ∈ V.W, ∀ z ∈ V.D, V.b (y, z) = V.b (y, ‖z‖ • V.e)) ∧
    ContDiffOn ℝ 2 V.θ (V.W ×ˢ V.D) ∧
    DefPairMap V.S (V.W ×ˢ V.D) (fun z ↦ concatenate (V.θ z).1 (V.θ z).2) := by
  obtain ⟨A,h,hball,hrot,hθ,hd⟩ := chart_exists D
  refine ⟨A,h,rfl,?_⟩
  have hall (B : Anchored) (he : B = A) :
      (∀ x ∈ B.W, Metric.closedBall x (B.a x) ⊆ B.U) ∧
      (∀ y ∈ B.W, ∀ z ∈ B.D, B.b (y, z) = B.b (y, ‖z‖ • B.e)) ∧
      ContDiffOn ℝ 2 B.θ (B.W ×ˢ B.D) ∧
      DefPairMap B.S (B.W ×ˢ B.D) (fun z ↦ concatenate (B.θ z).1 (B.θ z).2) := by
    subst B
    exact ⟨hball,hrot,hθ,hd⟩
  exact hall _ (fixed_anchor_eq A h)

#print axioms fixed_anchor
#print axioms fixed_anchor_eq
#print axioms unitVisits
#print axioms unit_visits


end DefinableGradient.Polar.Exclusion
