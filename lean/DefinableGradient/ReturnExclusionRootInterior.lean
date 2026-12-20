module

public import DefinableGradient.ReturnExclusionRootAttained
public import DefinableGradient.ReturnExclusionInverseOriginal
public import DefinableGradient.ReturnExclusionRadialBound
public import DefinableGradient.ReturnMeasureOriginal
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), the open energy domain in a fixed radial slice -/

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

/-- Proposition 6.8 (prop:return), eq:return-interior, at a fixed
base point. All the bands of the chosen cap are retained. -/
def radialInterior (F : Fin j → Point ℓ × ℝ → ℝ) (ζ : ℝ → Point ℓ) (ρ α β : ℝ) :=
  {z ∈ 𝔸₀ ×ˢ Ioo α β | z.2 ∈ ⋃ i, (fun t ↦ F i (ζ z.1,t)) '' Ioo 0 ρ}

/-- Proposition 6.8 (prop:return), the function Υ on eq:return-interior. -/
def placedLabel (S : Point ℓ × ℝ → ℝ) (ζ : ℝ → Point ℓ) (z : ℝ × ℝ) := S (ζ z.1,z.2)

/-- Proposition 6.8 (prop:return), eq:return-bad-radius. The two
endpoints are included in the test on the closed annulus. -/
def discardedRadii (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (h : ℝ → ℝ) (γ α β : ℝ) :=
  {r ∈ 𝔸 | ¬ ∃ e ∈ {t ∈ Ioo α β | (r,t) ∈ D},
    energy f r e ≤ γ * h e ∧ |radial f r e| ≤ γ}

#print axioms radialInterior
#print axioms placedLabel
#print axioms discardedRadii

/-- Proposition 6.8 (prop:return), before eq:return-two-derivatives.
A finite exceptional set cannot contain an open energy interval,
so the chosen cap must have at least one band. -/
theorem band_number {A : Set ℝ} {B : Fin j → Set ℝ}
    (hj : j ≤ n.val) (he : α < β) (hs : Icc α β ⊆ A)
    (hfin : (A \ ⋃ i, B i).encard ≤ n.val) : 1 ≤ j ∧ j ≤ n.val := by
  refine ⟨?_,hj⟩
  by_contra! h
  have hz : j = 0 := by omega
  subst j
  have hf := Set.finite_of_encard_le_coe hfin
  rw [iUnion_of_empty,sdiff_empty] at hf
  exact (Icc_infinite he) (hf.subset hs)

#print axioms band_number

/-- Proposition 6.8 (prop:return), before eq:return-two-derivatives.
On every interior radius only the finitely many exceptional energies
of the cap can be missing. -/
theorem missing_energies {A : Set ℝ} (hR : R ∈ 𝔸₀) (hs : Icc α β ⊆ A)
    (hfin : (A \ ⋃ i, (fun t ↦ F i (ζ R, t)) '' Ioo 0 ρ).encard ≤ n.val) :
    (Ioo α β \ {t ∈ Ioo α β | (R,t) ∈ radialInterior F ζ ρ α β}).Finite := by
  apply (Set.finite_of_encard_le_coe hfin).subset
  rintro t ⟨ht,h⟩
  exact ⟨hs (Ioo_subset_Icc_self ht),fun hh ↦ h ⟨ht,⟨hR,ht⟩,hh⟩⟩

#print axioms missing_energies

/-- Proposition 6.8 (prop:return), eq:return-interior. Pull back the
open image of each band map by the radial placement, then take the
union inside the open radius-energy rectangle. The inverse function
theorem on the bands gives smoothness and the open label range. -/
theorem interior_regular
    (ho : IsOpen O) (hζ : ContDiffOn ℝ 2 ζ 𝔸₀) (hm : MapsTo ζ 𝔸₀ O)
    (hc : ∀ i, ContDiffOn ℝ 2 (F i) (O ×ˢ Ioo 0 ρ))
    (hi : ∀ i, ∀ y ∈ O, ∀ s ∈ Ioo 0 ρ,
      0 < deriv (fun t ↦ F i (y, t)) s ∧ S (y, F i (y, s)) = s) :
    IsOpen (radialInterior F ζ ρ α β) ∧
    ContDiffOn ℝ 1 (placedLabel S ζ) (radialInterior F ζ ρ α β) ∧
    MapsTo (placedLabel S ζ) (radialInterior F ζ ρ α β) (Ioo 0 ρ) := by
  let P := 𝔸₀ ×ˢ Ioo α β
  let f := fun p : ℝ × ℝ ↦ (ζ p.1,p.2)
  let B := fun i ↦ (fun z ↦ (z.1,F i z)) '' (O ×ˢ Ioo 0 ρ)
  have hb (i) : IsOpen (B i) ∧ ContDiffOn ℝ 2 S (B i) :=
    (band_inverse (Z := univ) ho (hc i) (fun _ _ _ _ ↦ mem_univ _) (hi i)).2
  have hf : ContDiffOn ℝ 2 f P :=
    (hζ.comp contDiffOn_fst (show MapsTo Prod.fst P 𝔸₀ from fun _ h ↦ h.1)).prodMk contDiffOn_snd
  have hp : IsOpen P := isOpen_Ioo.prod isOpen_Ioo
  have hmem (z) (hz : z ∈ radialInterior F ζ ρ α β) : ∃ i, f z ∈ B i := by
    obtain ⟨i,s,hs,he⟩ := mem_iUnion.mp hz.2
    exact ⟨i,(ζ z.1,s),⟨hm hz.1.1,hs⟩,Prod.ext rfl he⟩
  refine ⟨?_,?_,?_⟩
  · have he : radialInterior F ζ ρ α β = P ∩ f ⁻¹' (⋃ i, B i) := by
      ext z
      constructor
      · exact fun hz ↦ ⟨hz.1,mem_iUnion.mpr (hmem z hz)⟩
      · rintro ⟨hz,h⟩
        obtain ⟨i,⟨y,s⟩,⟨_,hs⟩,he⟩ := mem_iUnion.mp h
        obtain ⟨rfl,he'⟩ := Prod.mk.inj he
        exact ⟨hz,mem_iUnion.mpr ⟨i,s,hs,he'⟩⟩
    rw [he]
    exact hf.continuousOn.isOpen_inter_preimage hp (isOpen_iUnion fun i ↦ (hb i).1)
  · intro z hz
    obtain ⟨i,h⟩ := hmem z hz
    have hh := ((hb i).2.contDiffAt ((hb i).1.mem_nhds h)).comp z
      (hf.contDiffAt (hp.mem_nhds hz.1))
    exact (hh.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffWithinAt
  · intro z hz
    obtain ⟨i,s,hs,he⟩ := mem_iUnion.mp hz.2
    change S (ζ z.1,z.2) ∈ _
    rw [← he,(hi i _ (hm hz.1.1) _ hs).2]
    exact hs

#print axioms interior_regular

end DefinableGradient.Polar.Exclusion
