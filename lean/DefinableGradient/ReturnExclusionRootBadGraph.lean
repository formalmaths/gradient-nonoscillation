module

public import DefinableGradient.ReturnExclusionRootWorkCap
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Proposition 6.8 (prop:return), joint graph of the inverse label on the open energy sections -/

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

variable {𝓢 : OMinimal} {m d : ℕ} {W U : Set (Point m)} {Y : Point m × ℝ → Point ℓ}
    {x : Point d → Point m} {r e t : Point d → ℝ} {E₁ E₂ : Point m → ℝ}
    {k : Point m × ℝ → ℝ}
local notation "𝓘" => (fun ξ ↦ radialInterior F (fun R ↦ Y (ξ,R)) ρ (E₁ ξ) (E₂ ξ))
local notation "𝓛" => (fun ξ ↦ placedLabel S (fun R ↦ Y (ξ,R)))

/-- Proposition 6.8 (prop:return), eq:return-interior and
eq:return-retained. The inverse graph over the variable open
energy interval is definable jointly with the base point. -/
theorem section_test (hm : 0 < m) (hℓ : 0 < ℓ) (hY : Cap.DefGraph 𝓢 (W ×ˢ 𝔸) Y)
    (hy : MapsTo Y (W ×ˢ 𝔸) O) (hs : W ⊆ U)
    (h₁ : 𝓢.DefScalar U E₁) (h₂ : 𝓢.DefScalar U E₂)
    (hF : ∀ i, Cap.DefGraph 𝓢 (O ×ˢ Ioo 0 ρ) (singletonCoord ∘ F i))
    (hi : ∀ i, ∀ y ∈ O, ∀ s ∈ Ioo 0 ρ, S (y, F i (y, s)) = s)
    (hd : 0 < d) (hx : Tuple x) (hr : Term r) (he : Term e) (ht : Term t) :
    Test 𝓢 (fun z ↦ x z ∈ W ∧ (r z,e z) ∈ 𝓘 (x z) ∧ t z = 𝓛 (x z) (r z,e z)) := by
  have hb : Test 𝓢 (fun z ↦ ∃ a b : ℝ, (x z ∈ U ∧ a = E₁ (x z)) ∧
      (x z ∈ U ∧ b = E₂ (x z)) ∧ e z ∈ Ioo a b) := by
    apply exists_real hd
    apply exists_real (Nat.succ_pos _)
    have hv := (hx.lift 1).lift 1
    have ha := (second d 1 0).lift 1
    have hb := second (d+1) 1 0
    have hw := (he.lift 1).lift 1
    exact (scalar h₁ (Nat.succ_pos _) hm hv ha).conj
      ((scalar h₂ (Nat.succ_pos _) hm hv hb).conj ((ha.lt hw 𝓢).conj (hw.lt hb 𝓢)))
  have h : Test 𝓢 (fun z ↦ r z ∈ 𝔸₀ ∧
      ∃ y : Point ℓ, ((x z,r z) ∈ W ×ˢ 𝔸 ∧ y = Y (x z,r z)) ∧
        ∃ i, (y,t z) ∈ O ×ˢ Ioo 0 ρ ∧ e z = F i (y,t z)) := by
    apply (hr.inSet 𝓢 (convex_Ioo _ _)).conj
    apply exists_point hd hℓ
    have hd' := Nat.add_pos_left hd ℓ
    have hg := graph (graph_iff.mp hY) hd' (Nat.succ_pos _)
      ((hx.lift ℓ).cat (hr.lift ℓ).single) (second d ℓ)
    apply Test.conj
    · apply iff_test hg
      intro z
      let w := fstCoord d ℓ z
      change (Cap.pair (x w,r w) ∈ Cap.pair '' (W ×ˢ 𝔸) ∧
        last d ℓ z = Y (readPair (Cap.pair (x w,r w)))) ↔ _
      rw [Both.pair_mem,read_pair]
    · exact Test.ex _ fun i ↦ band_value_test (hF i) hd' (second d ℓ) (ht.lift ℓ) (he.lift ℓ)
  apply iff_test (hb.conj h)
  intro z
  constructor
  · rintro ⟨⟨_,_,⟨_,rfl⟩,⟨_,rfl⟩,he'⟩,hr',_,⟨hxy,rfl⟩,i,⟨ho,ht'⟩,hval⟩
    refine ⟨hxy.1,⟨⟨hr',he'⟩,mem_iUnion.mpr ⟨i,t z,ht',hval.symm⟩⟩,?_⟩
    change t z = S (Y (x z,r z),e z)
    rw [hval,hi i _ ho _ ht']
  · rintro ⟨hx',⟨⟨hr',he'⟩,hmem⟩,hval⟩
    obtain ⟨i,s,hst,hf⟩ := mem_iUnion.mp hmem
    have hxy : (x z,r z) ∈ W ×ˢ 𝔸 := ⟨hx',Ioo_subset_Icc_self hr'⟩
    have ho := hy hxy
    change F i (Y (x z,r z),s) = e z at hf
    change t z = S (Y (x z,r z),e z) at hval
    rw [← hf,hi i _ ho _ hst] at hval
    refine ⟨⟨_,_,⟨hs hx',rfl⟩,⟨hs hx',rfl⟩,he'⟩,hr',_,⟨hxy,rfl⟩,i,?_⟩
    rw [hval]
    exact ⟨⟨ho,hst⟩,hf.symm⟩

#print axioms section_test

end DefinableGradient.Polar.Exclusion
