module

public import DefinableGradient.ReturnExclusionBandData

/-! # The chain and tangent identities on a normalized band -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable (D : CapData)
local notation "κ" => D.C.k.val
local notation "μ" => (D.C.m + 1)
local notation "δ" => (κ + (μ + κ))
variable {X : Point (D.C.m + 1) × ℝ → AtlasTriple D}
    {ν : Point D.C.k × ℝ} {F : Point (D.C.m + 1) × ℝ → ℝ} {O : Set (Point (D.C.m + 1))}

/-- Proposition 6.8 (prop:return, eq:return-band-chain and
eq:return-band-tangent). Substitute the normalizations from the
inverse metric and radial scaling in the two cap identities. -/
theorem band_chain (hO : O ∈ D.C.polarFamily)
    (hp : ∀ y ∈ O, ∀ s ∈ Ioo 0 ν.2, 0 < deriv (fun t ↦ F (y, t)) s)
    (hc : ∀ y ∈ O, ∀ s ∈ Ioo 0 ν.2,
      let v := deriv (fun t ↦ (X (y, t)).1) s
      let x := X (y, s)
      ‖v‖ ≤ 2 * D.C.k.val ∧ deriv (fun t ↦ F (y, t)) s = D.L.a y * ⟪x.2.2, v⟫ ∧
      gradient (fun u ↦ F (u, s)) y =
        x.2.1 + D.L.a y • toEuclideanLin (jacobian (fun u ↦ (X (u, s)).1) y)ᵀ x.2.2) :
    let σ := fun z ↦ (X z).1
    ∀ y ∈ O, ∀ s ∈ Ioo 0 ν.2,
    gradient (fun z ↦ F (z, s)) y = toEuclideanLin (D.L.gbar y) (bandV D X (y, s)) +
      toEuclideanLin (jacobian (fun z ↦ σ (z, s)) y).transpose (bandP D X (y, s)) ∧
    0 < deriv (fun t ↦ F (y, t)) s ∧
    deriv (fun t ↦ F (y, t)) s = ⟪bandP D X (y, s), deriv (fun t ↦ σ (y, t)) s⟫ ∧
    ‖deriv (fun t ↦ σ (y, t)) s‖ ≤ 2 * (κ : ℝ) := by
  intro σ y hy s hs
  obtain ⟨hb,hf,hg⟩ := hc y hy s hs
  have h := (normalized D (X := X) (z := (y,s)) (hO.1 hy)).1
  refine ⟨?_,hp y hy s hs,?_,hb⟩
  · rw [h,bandP,map_smul]
    exact hg
  rw [bandP,real_inner_smul_left]
  exact hf

/-- Proposition 6.8 (prop:return, eq:return-normalization through
eq:return-band-end). Restrict a graph on the open radial cylinder
without changing its radius or its underlying function. -/
theorem band_restrict {W : Set (Point μ)} {ρ : ℝ} {n : ℕ} {g : Point μ × ℝ → Point n}
    (hn : 0 < n) (hw : W ∈ D.C.polarFamily) (hs : W ⊆ O)
    (hg : Cap.DefGraph D.C.S (O ×ˢ Ioo 0 ρ) g) :
    Cap.DefGraph D.C.S (W ×ˢ Ioo 0 ρ) g :=
  graph_iff.mpr (D.C.S.defMap_subset (Nat.succ_pos _) hn
    (graph_iff.mp hg) (Atlas.cylinder_def D hw.2.1 ρ) (image_mono (prod_mono_left hs)))

#print axioms band_chain
#print axioms band_restrict

end DefinableGradient.Polar.Exclusion
