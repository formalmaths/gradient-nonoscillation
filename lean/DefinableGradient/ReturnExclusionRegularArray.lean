module

public import DefinableGradient.ReturnExclusionRegularRow
public import DefinableGradient.ReturnHeightOriginal

/-! # All comparison rows in the coordinates of Lemma 6.6 -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

namespace Regular

open Return

variable {m r : ℕ} {S : OMinimal} {O : Set (Point (m + 1))}
    {b τ l ρ : ℝ} {φ : Fin r → Fin (m + 1) → Point (m + 1) → ℝ → ℝ}
local notation "𝕍" => (Icc (3 / 5 : ℝ) (9 / 10))

/-- Proposition 6.8 (prop:return, eq:return-regular-set).
The set B of bad radii at ξ. Every height in the open threshold
interval has a witness in one of the rows of one of the bands. -/
def bad (a : Point m → ℝ) (g : Point (m + 1) → Mat (m + 1))
    (φ : Fin r → Fin (m + 1) → Point (m + 1) → ℝ → ℝ)
    (b τ l ρ : ℝ) (ξ : Point m) : Set ℝ :=
  {v ∈ 𝕍 | ∀ c ∈ Ioo b (2 * b), ∃ j i, ∃ s ∈ Ioo 0 ρ,
    let y := Lift.pair ξ (v * a ξ)
    let w := gradient (fun z ↦ φ j i z s) y
    |φ j i y s| = c ∧ (|deriv (φ j i y) s| < l ∨
      τ * |deriv (φ j i y) s| < v * a ξ * Real.sqrt ⟪w, toEuclideanLin (g y)⁻¹ w⟫)}

/-- Proposition 6.8 (prop:return, eq:return-regular-set).
Index the height array by all pairs of band and row indices. Pairing
the two base blocks is the canonical Euclidean identification. -/
def packet (φ : Fin r → Fin (m + 1) → Point (m + 1) → ℝ → ℝ)
    (x : (Point m × ℝ) × ℝ) : Point (r * (m + 1)) :=
  WithLp.toLp 2 fun k ↦ φ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    (Cap.pair x.1) x.2

/-- Proposition 6.8 (prop:return, eq:return-regular-set).
The joint regularity and graph hypotheses of Lemma 6.6 hold on the
preimage of the original domain, with all r(m+1) components. -/
theorem array (hr : 0 < r) (hφ : ∀ j i,
      let f := fun z : Point (m + 1) × ℝ ↦ φ j i z.1 z.2
      ContDiffOn ℝ 1 f (O ×ˢ Ioo 0 ρ) ∧ Cap.DefGraph S (O ×ˢ Ioo 0 ρ) (singletonCoord ∘ f)) :
    let P := @Cap.pair m ⁻¹' O
    ContDiffOn ℝ 1 (packet φ) (P ×ˢ Ioo 0 ρ) ∧ DefHeight S (P ×ˢ Ioo 0 ρ) (packet φ) := by
  intro P
  let f := fun x : (Point m × ℝ) × ℝ ↦ (Cap.pair x.1, x.2)
  let e := (Cover.patchSplit m).symm
  let H := O ×ˢ Ioo 0 ρ
  let G := fun x : Point (m + 1) × ℝ ↦ (WithLp.toLp 2 (fun k ↦
    φ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 x.1 x.2) : Point (r * (m + 1)))
  have hG : ContDiffOn ℝ 1 G H := contDiffOn_euclidean.mpr fun k ↦
    (hφ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).1
  have hX : S.DefSet (Cap.pair '' H) := S.domain (graph_iff.mp (hφ ⟨0, hr⟩ 0).2)
  have hd : Cap.DefGraph S H G := graph_iff.mpr (Levels.BandCells.array_def
    (Nat.succ_pos _) hX fun k ↦ graph_iff.mp
      (hφ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).2)
  have h : MapsTo f (P ×ˢ Ioo 0 ρ) H := fun _ h ↦ ⟨h.1,h.2⟩
  refine ⟨hG.comp ((e.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn h, ?_⟩
  have he : f '' (P ×ˢ Ioo 0 ρ) = H := by
    apply Subset.antisymm h.image_subset
    rintro ⟨y, s⟩ ⟨hy, hs⟩
    obtain ⟨w, rfl⟩ := e.surjective y
    exact ⟨(w, s), ⟨hy, hs⟩, rfl⟩
  let M := fun y ↦ concatenate (Cap.pair y) (G y)
  change S.DefSet ((M ∘ f) '' (P ×ˢ Ioo 0 ρ))
  rw [image_comp, he]
  exact hd

#print axioms bad
#print axioms packet
#print axioms array

end DefinableGradient.Polar.Exclusion.Regular
