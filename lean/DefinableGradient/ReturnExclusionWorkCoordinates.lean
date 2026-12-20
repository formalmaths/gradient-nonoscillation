module

public import DefinableGradient.ReturnDiskOriginal
public import DefinableGradient.ReturnExclusionRootVisits
public import DefinableGradient.ReturnExclusionRootOriginal
public import DefinableGradient.SphereFieldDiagonal
public import DefinableGradient.AnnulusOriginal
public import DefinableGradient.Comparison

/-! # Changing between scalar and packed radial coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Return

variable {m : ℕ} {q : ℕ+} {S : OMinimal} {O : Set (Point (m + 1))}
    {F : Point (m + 1) × ℝ → ℝ} {ρ : ℝ}

/-- Proposition 6.8 (prop:return, eq:return-work-rows). The domain O
and the testing matrix in product coordinates. -/
theorem work_matrix {W : Set (Point m)} {L : Point (m + 1) → Mat (m + 1)}
    (hO : O ⊆ Lift.cylinder W (Ioi 0)) (ho : IsOpen O) (hd : S.DefSet O)
    (hc : ContDiffOn ℝ 1 L O) (hL : S.DefMatrix O L) :
    let P := @Cap.pair m ⁻¹' O
    P ⊆ W ×ˢ Ioi 0 ∧ IsOpen P ∧ DefProduct S P ∧
    ContDiffOn ℝ 1 (L ∘ Cap.pair) P ∧
    Cap.DefGraph S P (Cap.matrixCoords ∘ (L ∘ Cap.pair)) := by
  let e := (Cover.patchSplit m).symm
  intro P
  have h : Cap.pair '' P = O := by
    apply Subset.antisymm (image_preimage_subset _ _)
    intro y hy
    obtain ⟨w,rfl⟩ := e.surjective y
    exact ⟨w,hy,rfl⟩
  refine ⟨?_,ho.preimage e.continuous,?_,hc.comp e.contDiff.contDiffOn
    (mapsTo_preimage _ _),?_⟩
  · rintro ⟨x,t⟩ hxt
    have h' := hO hxt
    change Lift.base (Lift.pair x t) ∈ W ∧ Lift.last (Lift.pair x t) ∈ Ioi 0 at h'
    rw [(Lift.Annulus.projections x t).1,(Lift.Annulus.projections x t).2] at h'
    exact h'
  · rwa [DefProduct,h]
  · let M := fun y ↦ concatenate y (Cap.matrixCoords (L y))
    change S.DefSet ((M ∘ Cap.pair) '' P)
    rw [image_comp,h]
    exact hL

/-- Proposition 6.8 (prop:return, eq:return-work-rows). Pull the band
back by the linear pairing, preserving the full height graph and
the derivative in the label. -/
theorem work_height (hc : ContDiffOn ℝ 2 F (O ×ˢ Ioo 0 ρ))
    (hd : Cap.DefGraph S (O ×ˢ Ioo 0 ρ) (singletonCoord ∘ F))
    (hp : ∀ y ∈ O, ∀ s ∈ Ioo 0 ρ, 0 < deriv (fun t ↦ F (y, t)) s) :
    let P := @Cap.pair m ⁻¹' O
    let H := fun x : (Point m × ℝ) × ℝ ↦ F (Cap.pair x.1,x.2)
    ContDiffOn ℝ 2 H (P ×ˢ Ioo 0 ρ) ∧ DefHeight S (P ×ˢ Ioo 0 ρ) (singletonCoord ∘ H) ∧
    ∀ y ∈ P, ∀ s ∈ Ioo 0 ρ, 0 < deriv (fun t ↦ H (y, t)) s := by
  let e := (Cover.patchSplit m).symm
  let f := fun x : (Point m × ℝ) × ℝ ↦ (Cap.pair x.1,x.2)
  intro P H
  have h : MapsTo f (P ×ˢ Ioo 0 ρ) (O ×ˢ Ioo 0 ρ) := fun _ h ↦ ⟨h.1,h.2⟩
  refine ⟨hc.comp ((e.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn h,?_,
    fun y hy ↦ hp _ hy⟩
  have he : f '' (P ×ˢ Ioo 0 ρ) = O ×ˢ Ioo 0 ρ := by
    apply Subset.antisymm h.image_subset
    rintro ⟨y,s⟩ ⟨hy,hs⟩
    obtain ⟨w,rfl⟩ := e.surjective y
    exact ⟨(w,s),⟨hy,hs⟩,rfl⟩
  let M := fun y ↦ concatenate (Cap.pair y) (singletonCoord (F y))
  change S.DefSet ((M ∘ f) '' (P ×ˢ Ioo 0 ρ))
  rw [image_comp,he]
  exact hd

#print axioms work_matrix
#print axioms work_height


end DefinableGradient.Polar.Exclusion
