module

public import DefinableGradient.ReturnExclusionRegularArray

/-! # The two regularity tests and the inverse product metric -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

namespace Regular

open Return
variable (C : Width) {r : ℕ} {b τ l ρ : ℝ}
    {φ : Fin r → Fin (C.m + 1) → Point (C.m + 1) → ℝ → ℝ}
    {O : Set (Point (C.m + 1))} {W : Set (Point C.m)}
    {g : Point (C.m + 1) → Mat (C.m + 1)}
local notation "𝕍" => (Icc (3 / 5 : ℝ) (9 / 10))


/-- Proposition 6.8 (prop:return, eq:return-regular-set).
Read the inverse product metric in the original packed coordinates.
Each of the two failed tests agrees with the corresponding test of
Lemma 6.6 at the same height, band and row. -/
theorem test_iff (ho : IsOpen O)
    (hy : ∀ ξ ∈ W, ∀ v ∈ 𝕍, Lift.pair ξ (v * C.a ξ) ∈ O)
    (hg : ∀ y ∈ O, (g y)⁻¹ = diskDiag (C.g (Lift.base y))⁻¹ (1 : Mat 1))
    (hφ : ∀ j i,
      let f := fun z : Point (C.m + 1) × ℝ ↦ φ j i z.1 z.2
      ContDiffOn ℝ 1 f (O ×ˢ Ioo 0 ρ) ∧ Cap.DefGraph C.S (O ×ˢ Ioo 0 ρ) (singletonCoord ∘ f))
    {ξ : Point C.m} (hξ : ξ ∈ W) {v : ℝ} (hv : v ∈ 𝕍)
    (j : Fin r) (i : Fin (C.m + 1)) {s : ℝ} (hs : s ∈ Ioo 0 ρ) (c : ℝ) :
    let y := Lift.pair ξ (v * C.a ξ)
    let w := gradient (fun u ↦ φ j i u s) y
    let k := finProdFinEquiv (j, i)
    (|φ j i y s| = c ∧ (|deriv (φ j i y) s| < l ∨
      τ * |deriv (φ j i y) s| < v * C.a ξ * Real.sqrt ⟪w, toEuclideanLin (g y)⁻¹ w⟫)) ↔
      (|Height.row C (packet φ) k ξ v s| = c ∧
        ((ξ, v), s) ∉ Height.regular C W τ l ρ (packet φ) k) := by
  let z := (ξ, v * C.a ξ)
  intro y w k
  let f := fun p : Point (C.m + 1) × ℝ ↦ φ j i p.1 p.2
  have hm : y ∈ O := hy ξ hξ v hv
  have hf : DifferentiableAt ℝ f (y, s) :=
    ((hφ j i).1.contDiffAt ((ho.prod isOpen_Ioo).mem_nhds ⟨hm, hs⟩)).differentiableAt
      one_ne_zero
  have hd : DifferentiableAt ℝ (fun u ↦ f (u, s)) y :=
    hf.comp y (differentiableAt_id.prodMk (differentiableAt_const s))
  have hu : Height.dual C ξ (heightGradient (fun x ↦ f (Cap.pair x.1, x.2)) z s) =
      Real.sqrt ⟪w, toEuclideanLin (g y)⁻¹ w⟫ := by
    rw [Height.dual, work_gradient hd, hg y hm,
      show Lift.base y = ξ from (Lift.Annulus.projections ξ (v * C.a ξ)).1]
    rfl
  have heq : Height.row C (packet φ) k ξ v = φ j i y := by
    funext t
    simp only [k, Height.row, packet, Equiv.symm_apply_apply]
    rfl
  change (_ ∧ _) ↔ (_ ∧ ¬ (_ ∧ _ ∧ _ ∧ _ ∧ _))
  rw [heq]
  apply and_congr_right
  intro _
  simp only [hξ, Height.radialRange, hv, hs, true_and, k, packet, Equiv.symm_apply_apply]
  change _ ↔ ¬ (l ≤ |deriv (φ j i y) s| ∧ v * C.a ξ * Height.dual C ξ
    (heightGradient (fun x ↦ f (Cap.pair x.1, x.2)) z s) ≤ τ * |deriv (φ j i y) s|)
  rw [hu, not_and_or, not_le, not_le]

/-- Proposition 6.8 (prop:return, eq:return-regular-set).
Reindex the finite family of rows to identify the exact set B. -/
theorem bad_eq (ho : IsOpen O)
    (hy : ∀ ξ ∈ W, ∀ v ∈ 𝕍, Lift.pair ξ (v * C.a ξ) ∈ O)
    (hg : ∀ y ∈ O, (g y)⁻¹ = diskDiag (C.g (Lift.base y))⁻¹ (1 : Mat 1))
    (hφ : ∀ j i,
      let f := fun z : Point (C.m + 1) × ℝ ↦ φ j i z.1 z.2
      ContDiffOn ℝ 1 f (O ×ˢ Ioo 0 ρ) ∧ Cap.DefGraph C.S (O ×ˢ Ioo 0 ρ) (singletonCoord ∘ f))
    {ξ : Point C.m} (hξ : ξ ∈ W) :
    bad C.a g φ b τ l ρ ξ = Height.badRadii C W b τ l ρ (packet φ) ξ := by
  ext v
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨hv, fun c hc ↦ ?_⟩
    obtain ⟨j, i, s, hs, ht⟩ := h c hc
    exact ⟨_, s, hs, (test_iff C ho hy hg hφ hξ hv j i hs c).mp ht⟩
  · rintro ⟨hv, h⟩
    refine ⟨hv, fun c hc ↦ ?_⟩
    obtain ⟨k, s, hs, ht⟩ := h c hc
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
    exact ⟨j, i, s, hs, (test_iff C ho hy hg hφ hξ hv j i hs c).mpr ht⟩

/-- Proposition 6.8 (prop:return, eq:return-regular-set).
Read the inverse product metric in the original packed coordinates.
The two failed tests in B give a failure of regularity in Lemma 6.6
for the very same height, band and row. -/
theorem bad_subset (ho : IsOpen O)
    (hy : ∀ ξ ∈ W, ∀ v ∈ 𝕍, Lift.pair ξ (v * C.a ξ) ∈ O)
    (hg : ∀ y ∈ O, (g y)⁻¹ = diskDiag (C.g (Lift.base y))⁻¹ (1 : Mat 1))
    (hφ : ∀ j i,
      let f := fun z : Point (C.m + 1) × ℝ ↦ φ j i z.1 z.2
      ContDiffOn ℝ 1 f (O ×ˢ Ioo 0 ρ) ∧ Cap.DefGraph C.S (O ×ˢ Ioo 0 ρ) (singletonCoord ∘ f))
    {ξ : Point C.m} (hξ : ξ ∈ W) :
    bad C.a g φ b τ l ρ ξ ⊆ Height.badRadii C W b τ l ρ (packet φ) ξ := by
  exact (bad_eq C ho hy hg hφ hξ).subset

#print axioms test_iff
#print axioms bad_eq
#print axioms bad_subset

end DefinableGradient.Polar.Exclusion.Regular
