module

public import DefinableGradient.ReturnExclusionRootInteriorBound
public import DefinableGradient.ReturnExclusionWorkRow
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), the interior comparison parameter -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Bands Return Levels.Choice Levels.EnergyBands
local notation "𝔸" => Icc (1 / 2 : ℝ) 1
local notation "𝔸₀" => Ioo (1 / 2 : ℝ) 1
variable {ℓ j : ℕ} {n N : ℕ+} {O : Set (Point ℓ)} {Z : Set (Point ℓ × ℝ)}
    {F : Fin j → Point ℓ × ℝ → ℝ} {S : Point ℓ × ℝ → ℝ} {ζ : ℝ → Point ℓ}
    {ρ γ α β : ℝ} {R E s : ℝ}

/-- Proposition 6.8 (prop:return), eq:return-middle. Outside the
discarded radial set, select a good energy and then an actual band
parameter attaining it. Clear the positive tangential derivative
in both partial derivative inequalities. -/
theorem middle_parameter (hζ : ContDiffOn ℝ 2 ζ 𝔸₀)
    (ho : IsOpen O) (hc : ∀ i, ContDiffOn ℝ 2 (F i) (O ×ˢ Ioo 0 ρ))
    (hi : ∀ i, ∀ y ∈ O, ∀ s ∈ Ioo 0 ρ,
      0 < deriv (fun t ↦ F i (y, t)) s ∧ S (y, F i (y, s)) = s)
    {h : ℝ → ℝ} {y : Point ℓ}
    (hR : R ∈ 𝔸 \ discardedRadii (radialInterior F ζ ρ α β) (placedLabel S ζ) h γ α β)
    (hy : y ∈ O) (he : y = ζ R) :
    ∃ i, ∃ s ∈ Ioo 0 ρ, F i (y,s) ∈ Ioo α β ∧
      1 ≤ γ * h (F i (y,s)) * deriv (fun t ↦ F i (y,t)) s ∧
      |fderiv ℝ (fun v ↦ F i (v,s)) y (deriv ζ R)| ≤ γ * deriv (fun t ↦ F i (y,t)) s := by
  obtain ⟨e,⟨he',hA⟩,h₁,h₂⟩ := not_not.mp (fun h ↦ hR.2 ⟨hR.1,h⟩)
  obtain ⟨i,s,hs,hf⟩ := mem_iUnion.mp hA.2
  change F i (ζ R,s) = e at hf
  rw [← he] at hf
  obtain ⟨_,_,hE,hr⟩ := two_derivatives (Z := univ) ho hζ hA.1.1 (hc i)
    (fun _ _ _ _ ↦ mem_univ _) (hi i) hy he hs hf
  have hp := (hi i y hy s hs).1
  refine ⟨i,s,hs,hf.symm ▸ he',?_,?_⟩
  · rw [hE,inv_le_iff_one_le_mul₀ hp] at h₁
    rw [hf]
    exact h₁
  · rw [hr,abs_div,abs_neg,abs_of_pos hp,div_le_iff₀ hp] at h₂
    exact h₂

#print axioms middle_parameter

variable (A : Width) {W₅ Y : Set (Point A.m)}
    {P B : Set (Point (A.m + 1))} {a : Point (A.m + 1) → ℝ}
    {g L : Point (A.m + 1) → Mat (A.m + 1)}
    {Z₀ : Point A.m × ℝ → Point (A.m + 1)}
    {E₁ E₂ : Point A.m → ℝ} {k : Point A.m × ℝ → ℝ} {κ b : ℝ}
    {G : Fin j → Point (A.m + 1) × ℝ → ℝ} {q : Point (A.m + 1) × ℝ → ℝ}

/-- Proposition 6.8 (prop:return), eq:return-middle. Take the interior
of the common family member, then invoke the row conclusion of Lemma 6.5
at the good energy. The bound applies to the maximum over all rows. -/
theorem middle (h₅ : W₅ ∈ A.family) (hY : Y ∈ A.family) (hs : B ⊆ P) (ho : IsOpen P)
    (hc : ∀ i, ContDiffOn ℝ 2 (G i) (P ×ˢ Ioo 0 ρ))
    (hi : ∀ i, ∀ y ∈ P, ∀ s ∈ Ioo 0 ρ,
      0 < deriv (fun t ↦ G i (y, t)) s ∧ q (y, G i (y, s)) = s)
    (hζ : ∀ x ∈ W₅, ContDiffOn ℝ 2 (fun t ↦ Z₀ (x, t)) 𝔸₀)
    (hwork : ∀ x ∈ Y, ∀ r ∈ 𝔸, ∀ y ∈ B, ∀ i, ∀ s ∈ Ioo 0 ρ,
      y = Z₀ (x, r) → 1 ≤ γ * k (x, G i (y, s)) * deriv (fun t ↦ G i (y, t)) s →
      |fderiv ℝ (fun v ↦ G i (v, s)) y (deriv (fun t ↦ Z₀ (x, t)) r)| ≤
        γ * deriv (fun t ↦ G i (y, t)) s →
        (∀ l, |workRow a g L (G i) l y s| ≤ 3 * κ * γ) ∧ 3 * κ * γ < b) :
    let ζ := fun x t ↦ Z₀ (x,t)
    let bad := fun x ↦ discardedRadii (radialInterior G (ζ x) ρ (E₁ x) (E₂ x))
      (placedLabel q (ζ x)) (fun e ↦ k (x,e)) γ (E₁ x) (E₂ x)
    ∃ W₆ ∈ A.family, IsOpen W₆ ∧ W₆ ⊆ W₅ ∩ Y ∧
      ∀ x ∈ W₆, ∀ r ∈ 𝔸 \ bad x, ∀ y ∈ B, y = ζ x r →
        ∃ i, ∃ s ∈ Ioo 0 ρ, E₁ x < G i (y,s) ∧ G i (y,s) < E₂ x ∧
          Finset.univ.sup' Finset.univ_nonempty (fun l ↦ |workRow a g L (G i) l y s|) < b := by
  intro ζ bad
  have hf := A.complete_family
  refine ⟨_,hf.interior_mem (hf.inter_mem h₅ hY),isOpen_interior,interior_subset,?_⟩
  intro x hx r hr y hy he
  obtain ⟨hx₅,hxY⟩ := interior_subset hx
  obtain ⟨i,s,hst,hE,hu,hv⟩ := middle_parameter (hζ x hx₅) ho hc hi hr (hs hy) he
  obtain ⟨hrow,hb⟩ := hwork x hxY r hr.1 y hy i s hst he hu hv
  exact ⟨i,s,hst,hE.1,hE.2,(Finset.sup'_lt_iff Finset.univ_nonempty).mpr
    fun l _ ↦ (hrow l).trans_lt hb⟩

#print axioms middle

end DefinableGradient.Polar.Exclusion
