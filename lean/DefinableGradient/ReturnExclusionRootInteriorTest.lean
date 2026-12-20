module

public import DefinableGradient.ReturnExclusionRootInterior
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), definability of the restricted inverse labels -/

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

variable {𝓢 : OMinimal} {m d : ℕ}
    {W : Set (Point m)} {Y : Point m × ℝ → Point ℓ}
    {x : Point d → Point m} {r e t : Point d → ℝ}

/-- Proposition 6.8 (prop:return), eq:return-interior. Test a scalar
band value by its definable graph, preserving the cylinder domain. -/
theorem band_value_test {B : Set (Point m × ℝ)} {g : Point m × ℝ → ℝ}
    (hg : Cap.DefGraph 𝓢 B (singletonCoord ∘ g)) (hd : 0 < d)
    (hx : Tuple x) (hr : Term r) (he : Term e) :
    Test 𝓢 (fun z ↦ (x z,r z) ∈ B ∧ e z = g (x z,r z)) := by
  have h := scalar (f := g ∘ readPair) (graph_iff.mp hg) hd (Nat.succ_pos _)
    (hx.cat hr.single) he
  apply iff_test h
  intro z
  change (Cap.pair (x z,r z) ∈ Cap.pair '' B ∧ e z = g (readPair (Cap.pair (x z,r z)))) ↔ _
  rw [Both.pair_mem,read_pair]

#print axioms band_value_test

/-- Proposition 6.8 (prop:return), eq:return-interior. Substitute the
placement and quantify over the finite list of bands. The parameter
t is also the value of Υ, by the cap inverse identity. -/
theorem interior_test (hℓ : 0 < ℓ) (hY : Cap.DefGraph 𝓢 (W ×ˢ 𝔸) Y)
    (hm : MapsTo Y (W ×ˢ 𝔸) O)
    (hF : ∀ i, Cap.DefGraph 𝓢 (O ×ˢ Ioo 0 ρ) (singletonCoord ∘ F i))
    (hi : ∀ i, ∀ y ∈ O, ∀ s ∈ Ioo 0 ρ, S (y, F i (y, s)) = s)
    (hd : 0 < d) (hx : Tuple x) (hr : Term r) (he : Term e) (ht : Term t) :
    Test 𝓢 (fun z ↦ x z ∈ W ∧ (r z, e z) ∈ radialInterior F (fun R ↦ Y (x z,R)) ρ α β ∧
      t z = placedLabel S (fun R ↦ Y (x z,R)) (r z, e z)) := by
  have h : Test 𝓢 (fun z ↦ r z ∈ 𝔸₀ ∧ e z ∈ Ioo α β ∧
      ∃ y : Point ℓ, ((x z,r z) ∈ W ×ˢ 𝔸 ∧ y = Y (x z,r z)) ∧
        ∃ i, (y,t z) ∈ O ×ˢ Ioo 0 ρ ∧ e z = F i (y,t z)) := by
    apply (hr.inSet 𝓢 (convex_Ioo _ _)).conj
    apply (he.inSet 𝓢 (convex_Ioo _ _)).conj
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
  apply iff_test h
  intro z
  constructor
  · rintro ⟨hr',he',_,⟨hy,rfl⟩,i,⟨ho,ht'⟩,hval⟩
    refine ⟨hy.1,⟨⟨hr',he'⟩,mem_iUnion.mpr ⟨i,t z,ht',hval.symm⟩⟩,?_⟩
    change t z = S (Y (x z,r z),e z)
    rw [hval,hi i _ ho _ ht']
  · rintro ⟨hx',⟨⟨hr',he'⟩,hmem⟩,hval⟩
    obtain ⟨i,s,hs,hf⟩ := mem_iUnion.mp hmem
    have hxy : (x z,r z) ∈ W ×ˢ 𝔸 := ⟨hx',Ioo_subset_Icc_self hr'⟩
    have ho := hm hxy
    change F i (Y (x z,r z),s) = e z at hf
    change t z = S (Y (x z,r z),e z) at hval
    rw [← hf,hi i _ ho _ hs] at hval
    exact ⟨hr',he',_,⟨hxy,rfl⟩,i,by rw [hval]; exact ⟨⟨ho,hs⟩,hf.symm⟩⟩

#print axioms interior_test

end DefinableGradient.Polar.Exclusion
