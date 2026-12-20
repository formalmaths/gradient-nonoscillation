module

public import DefinableGradient.PolarHeightRemainder

/-! # The late set of graph coordinates and the shifted base -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Height
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open FrameRows ExteriorOrder

variable (C : Excursions.Data) {t : ℝ} {y : Point C.m}

open FrameCalc FrameSmooth
variable {Ξ : Mat C.k} {S : Matrix (Fin C.k) (Fin C.m) ℝ}

variable {E : Set (Point (C.m + 1))} {τ : ℝ}

/-- Theorem 4.8 (nri:polar, eq:polar-remainder). The two estimates
hold together on a common exterior member. -/
theorem remainder (hE : E ∈ family C) (hf : ∀ τ : ℝ, 0 < τ → ∃ B ∈ C.exterior, B ⊆ C.positiveTimes ∧
      ∀ t ∈ B, ∀ y : Point C.m, ‖y - C.B t‖ ≤ C.H * C.ρ t →
        y ∈ C.U ∧ ‖transverse C y - Ξ‖ + ‖jacobian C.h y - S‖ < τ) :
    good C E ∈ C.exterior ∧ ∀ τ : ℝ, 0 < τ → ∃ B ∈ C.exterior, B ⊆ good C E ∧ ∀ t ∈ B,
      ‖C.h (base C t) - C.h (C.B t) -
      toEuclideanLin (jacobian C.h (C.B t)) (base C t - C.B t)‖ ≤ 2 * τ * C.H * C.ρ t ∧
      ‖normalized C t - toEuclideanLin Ξ (C.ω t)‖ ≤ (2 * C.H + 1) * τ := by
  have ht := (exterior_original C).1.1
  have hG (τ : ℝ) (hτ : 0 < τ) :
      ∃ B ∈ C.exterior, B ⊆ good C E ∧ ∀ t ∈ B,
        ∀ y : Point C.m, ‖y - C.B t‖ ≤ C.H * C.ρ t →
      y ∈ C.U ∧ ‖transverse C y - Ξ‖ + ‖jacobian C.h y - S‖ < τ := by
    obtain ⟨B,hB,hsub,h⟩ := hf _ hτ
    exact ⟨_,ht.inter hB hE.1.2.2,
      fun t h' ↦ ⟨h'.2,(h t h'.1 _ (horizontal C (hsub h'.1)).1).1⟩,fun t h' ↦ h t h'.1⟩
  obtain ⟨B,hB,hs,_⟩ := hG 1 one_pos
  refine ⟨ht.upward hB hs ((sep_subset _ _).trans (ht.domain hE.1.2.2)),?_⟩
  intro τ hτ
  obtain ⟨V,hV,hsub,h⟩ := hG τ hτ
  exact ⟨V,hV,hsub,fun t h' ↦ ⟨taylor C (hsub h').1.1 hτ (h t h'),
    normalized_bound C (hsub h').1.1 hτ (h t h')⟩⟩

/-- Theorem 4.8 (nri:polar). Extend the shifted base ϕ to all
of J, using any one value in the open cylinder off 𝔘. -/
theorem shifted (hE : E ∈ family C) :
    ∃ φ : ℝ → Point (C.m + 1), MapsTo φ C.J (smallDomain C) ∧
      ∀ t ∈ good C E, φ t = concatenate (base C t) (singletonCoord (C.ρ t)) := by
  classical
  obtain ⟨x,hx⟩ := (complete C).member_nonempty hE
  let φ := fun t ↦ if t ∈ good C E then concatenate (base C t) (singletonCoord (C.ρ t)) else x
  refine ⟨φ,?_,fun t ht ↦ ite_eq_left ht⟩
  intro t _
  by_cases h : t ∈ good C E
  · rw [show φ t = _ from ite_eq_left h]
    have hu : C.Q t ∈ smallDomain C := hE.2 h.1.2
    have h₁ : C.Q t (Fin.last C.m) = C.ρ t := Fin.append_right _ _ (0 : Fin 1)
    have h₂ : concatenate (base C t) (singletonCoord (C.ρ t)) (Fin.last C.m) = C.ρ t :=
      Fin.append_right _ _ (0 : Fin 1)
    exact ⟨(PolarTests.point_mem C _ _).mpr ⟨h.2,h.1.1.2⟩,h₂.trans_lt (h₁.symm.trans_lt hu.2)⟩
  rw [show φ t = _ from ite_eq_right h]
  exact hE.2 hx

#print axioms remainder
#print axioms shifted

end DefinableGradient.Polar.Height
