module

public import DefinableGradient.ReturnExclusionWorkRoot

/-! # Applying the disk work lemma on the selected lift and chart -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Return

open WidthVisits
variable (C : Excursions.Data) {a : Point C.m → ℝ} {U : Set (Point C.m)}
    (ha : a ∈ C.accessed) (hU : U ∈ C.baseFamily) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 3 a U)

variable (A : Anchored) (hA : A.toDisk = unitDisk (workWidth C ha hU ho hc))
local notation "D₀" => unitVisits A hA

local notation "μ" => C.m + 1
local notation "𝔸" => Icc (1 / 2 : ℝ) 1
local notation "𝕍" => Icc (3 / 5 : ℝ) (9 / 10)
local notation "u₀" => Lift.Annulus.quotient a
variable {W : Set (Point C.m)} {q : ℕ+} {Z : Point C.m → Point q}
    {O : Set (Point (C.m + 1))} {L : Point (C.m + 1) → Mat (C.m + 1)} {κ γ b ρ : ℝ}

/-- Proposition 6.8 (prop:return, eq:return-work to eq:return-work-rows).
Use the original field and the lift restricted to W₂. The range
and the physical energy are those of the original chart and the
displayed rows are the ones of Setting 5.11. -/
theorem work_at (P : Field C) {ι : Type} [Finite ι] {F : ι → Point μ × ℝ → ℝ}
    (hκ : 1 ≤ κ) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hρ : 0 < ρ) (hb : 3 * κ * γ < b)
    (hW : W ∈ C.baseFamily) (hwu : W ⊆ U) (hw : IsOpen W)
    (hz' : ContDiffOn ℝ 1 Z W) (hz : Bornology.IsBounded (Z '' W)) (hd : C.S.DefMap W Z)
    (hO : O ⊆ Lift.cylinder W (Ioi 0)) (hsub : O ⊆ C.polarDomain)
    (hop : IsOpen O) (hdO : C.S.DefSet O) (hL : ContDiffOn ℝ 1 L O) (hdL : C.S.DefMatrix O L)
    (hpay : ∀ y ∈ O ∩ u₀ ⁻¹' 𝕍, ∀ v : Point μ,
      ‖toEuclideanLin (L y) v‖ ≤ κ * Lift.last y *
        (‖fderiv ℝ Z (Lift.base y) (Lift.base v)‖ + |fderiv ℝ u₀ y v|))
    (hf : ∀ j, ContDiffOn ℝ 2 (F j) (O ×ˢ Ioo 0 ρ) ∧
      Cap.DefGraph C.S (O ×ˢ Ioo 0 ρ) (singletonCoord ∘ F j) ∧
      ∀ y ∈ O, ∀ s ∈ Ioo 0 ρ, 0 < deriv (fun t ↦ F j (y, t)) s) :
    ∃ G ∈ (D₀).family, IsOpen G ∧ ∃ Y ∈ (D₀).family, Y ⊆ G ∧ G ⊆ (D₀).W ∧
    ∃ U₂ ∈ C.𝓓, U₂ ∩ (D₀).Ldisk ⊆ (D₀).times ∩ (D₀).y ⁻¹' G ∧
    ∃ (w k : Point C.m × ℝ → ℝ) (l : ℕ+) (α : Point l) (h : Point C.m → Point l),
      Bornology.IsBounded (w '' (G ×ˢ univ)) ∧ ContinuousOn w (G ×ˢ univ) ∧
      Cap.DefGraph C.S (G ×ˢ univ) (singletonCoord ∘ k) ∧
      (∀ x ∈ G, ∀ E : ℝ, 0 ≤ k (x, E)) ∧
      (∀ x ∈ G, Integrable (fun E ↦ k (x, E)) ∧
        {E ∈ diskRange C.toNormal (D₀).θ x | k (x, E) = 0}.Finite) ∧
      (∀ x ∈ G, ∀ s t : ℝ, s < t →
        w (x,t) - w (x,s) = ∫ E in s..t, k (x,E)) ∧
      (∀ x ∈ G, ∀ s t : ℝ, s < t → 0 ≤ ∫ E in s..t, k (x,E)) ∧
      (∀ s ∈ U₂ ∩ (D₀).Ldisk, ∀ t ∈ U₂ ∩ (D₀).Ldisk, s ≤ t → Icc s t ⊆ U₂ ∩ (D₀).Ldisk →
        w ((D₀).y t,C.energy t) - w ((D₀).y s,C.energy s) ≤ 1 / 512 -
          (16 : ℝ)⁻¹ * Metric.diam ((fun r ↦ ‖profile (D₀).toWidth r‖) '' Icc s t)) ∧
      WorkGrid C.S G w l α h ∧
      ∀ x ∈ Y, ∀ r ∈ 𝔸, ∀ y ∈ O ∩ u₀ ⁻¹' 𝕍, ∀ j, ∀ s ∈ Ioo 0 ρ,
        y = Cap.pair ((D₀).ζ (x, r)) →
        1 ≤ γ * k (x,F j (y, s)) * deriv (fun t ↦ F j (y, t)) s →
        |fderiv ℝ (fun v ↦ F j (v, s)) y (deriv (fun t ↦ Cap.pair ((D₀).ζ (x, t))) r)| ≤
          γ * deriv (fun t ↦ F j (y, t)) s →
        (∀ i, |workRow P.a P.gbar L (F j) i y s| ≤ 3 * κ * γ) ∧ 3 * κ * γ < b := by
  obtain ⟨hk,hp,hfam⟩ := work_family C ha hU ho hc A hA
  have hw' : W ∈ (D₀).family := by
    rw [hfam]
    exact ⟨hW,hwu⟩
  exact work D₀ hk hp hκ hγ hρ hb hw' hw hz' hz hd hO hop hdO hL hdL
    hpay (work_metric C P hsub) hf

#print axioms work_at


end DefinableGradient.Polar.Exclusion
