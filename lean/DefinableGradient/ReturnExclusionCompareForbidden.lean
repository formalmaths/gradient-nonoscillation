module

public import DefinableGradient.ReturnExclusionCompareHessian
public import DefinableGradient.CapSeparateOriginal
public import DefinableGradient.ReturnExclusionWorkRow

/-! # The forbidden sign pair and the last use of the separation lemma -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable (D : HessianData)
    {y : Point (D.C.m + 1)} {s t r l : ℝ}
    {𝒢 : Set (Point (D.C.m + 1) → ℝ)} {z : Fin 2 → Point D.C.k}

/-- Proposition 6.8 (prop:return, eq:return-forbidden).
The actual pair of contact times belongs to the forbidden set:
restrict the simultaneous sign equalities to the chosen band's graphs
and reverse their orientation to agree with Lemma 5.19. -/
theorem forbidden_mem (hst : s < t) (hi : Icc s t ⊆ D.J) (hg : D.graphs ⊆ 𝒢)
    (hsign : ∀ i : Fin 2, ∀ G ∈ 𝒢, Real.sign (D.L.f (y, z i) - G y) =
      Real.sign (D.diff G (if i = 0 then s else t))) :
    (s, t) ∈ {p ∈ D.pairs | Icc p.1 p.2 ⊆ D.J ∧ ∀ G ∈ D.graphs, ∀ i : Fin 2,
      Real.sign (D.diff G (if i = 0 then p.1 else p.2)) =
        Real.sign (D.L.f (y, z i) - G y)} :=
  ⟨⟨hi (left_mem_Icc.mpr hst.le), hi (right_mem_Icc.mpr hst.le), hst⟩,
    hi, fun G hG i ↦ (hsign i G (hg hG)).symm⟩

#print axioms forbidden_mem

/-- Proposition 6.8 (prop:return, eq:return-witnesses, eq:return-signs,
eq:return-height, eq:return-forbidden). The very same pair is
excluded by Lemma 5.19. The supremum of the absolute values of
the finitely many rows is attained. -/
theorem forbidden (hy : y ∈ D.B) (hr : r ∈ Ioo 0 D.radius)
    (hl : l ∈ Ioo D.b (2 * D.b))
    (hz : ∀ i, z i ∈ D.cap ∩ D.dirs y ∧
      ‖D.L.Z (y, z i)‖ ≤ |fderiv ℝ D.u y (D.L.Y (y, z i))|)
    (h₀ : D.L.f (y, z 0) < D.F (y, r)) (h₁ : D.F (y, r) < D.L.f (y, z 1))
    (hb : ∀ j, |D.φ j y r| < D.b)
    (hreg : ∀ e ∈ Ioo 0 D.radius, ∀ j, |D.φ j y e| = l → D.reg y e j)
    (hst : s < t) (hi : Icc s t ⊆ D.J) (hg : D.graphs ⊆ 𝒢)
    (hsign : ∀ i : Fin 2, ∀ G ∈ 𝒢, Real.sign (D.L.f (y, z i) - G y) =
      Real.sign (D.diff G (if i = 0 then s else t))) : False := by
  have hmem := forbidden_mem D hst hi hg hsign
  have hm : D.ratio y r < D.b := by
    let g := fun j ↦ |D.φ j y r|
    obtain ⟨j, hj⟩ := (range_nonempty g).csSup_mem (finite_range g)
    exact hj.symm.trans_lt (hb j)
  have he := separation_original D y hy r hr l hl z hz h₀ h₁ hm hreg
  rw [he] at hmem
  exact hmem

#print axioms forbidden

end DefinableGradient.Polar.Exclusion
