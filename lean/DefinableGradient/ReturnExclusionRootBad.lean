module

public import DefinableGradient.ReturnExclusionRootBadPartials
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), joint definability of excluded radii -/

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

section Partial
variable {𝓢 : OMinimal} {m d : ℕ} {W : Set (Point m)} {I : Point m → Set (ℝ × ℝ)}
    {f : Point m → ℝ × ℝ → ℝ} {x : Point d → Point m} {r e t a b : Point d → ℝ}

/-- Proposition 6.8 (prop:return), eq:return-bad-radius.
The partial derivatives of the inverse label are definable
jointly in the base, radius and energy. -/
theorem section_partial_test
    (hg : ∀ {n : ℕ} {p : Point n → Point m} {u v w : Point n → ℝ}, 0 < n →
      Tuple p → Term u → Term v → Term w →
      Test 𝓢 (fun z ↦ p z ∈ W ∧ (u z, v z) ∈ I (p z) ∧ w z = f (p z) (u z, v z)))
    (ho : ∀ y ∈ W, IsOpen (I y))
    (hd : 0 < d) (hx : Tuple x) (hr : Term r) (he : Term e) (ha : Term a) (hb : Term b) :
    Test 𝓢 (fun z ↦ x z ∈ W ∧ (r z,e z) ∈ I (x z) ∧
      a z = energy (f (x z)) (r z) (e z) ∧ b z = radial (f (x z)) (r z) (e z)) := by
  obtain ⟨h,hh,hv⟩ := section_extension hg
  have ht : Test 𝓢 (fun z ↦ ∃ t : ℝ, x z ∈ W ∧ (r z,e z) ∈ I (x z) ∧
      t = f (x z) (r z,e z)) := by
    apply exists_real hd
    exact hg (Nat.succ_pos _) (hx.lift 1) (hr.lift 1) (he.lift 1) (second d 1 0)
  have hp : Tuple (fun z ↦ concatenate (x z) (coords (r z,e z))) := hx.cat (hr.single.cat he.single)
  have h₁ := scalar (Smooth.directional (Nat.succ_pos _) hh
    (concatenate (0:Point m) (coords (0,1)))).2
    hd (Nat.succ_pos _) hp ha
  have h₂ := scalar (Smooth.directional (Nat.succ_pos _) hh
    (concatenate (0:Point m) (coords (1,0)))).2
    hd (Nat.succ_pos _) hp hb
  apply iff_test (ht.conj (h₁.conj h₂))
  intro z
  constructor
  · rintro ⟨⟨_,hw,hi,_⟩,⟨_,h₁⟩,_,h₂⟩
    have H := section_partials hv ho hw hi
    exact ⟨hw,hi,h₁.trans H.1,h₂.trans H.2⟩
  · rintro ⟨hw,hi,h₁,h₂⟩
    have H := section_partials hv ho hw hi
    exact ⟨⟨_,hw,hi,rfl⟩,⟨mem_univ _,h₁.trans H.1.symm⟩,mem_univ _,h₂.trans H.2.symm⟩

#print axioms section_partial_test

end Partial
variable {𝓢 : OMinimal} {m d : ℕ} {W U : Set (Point m)} {Y : Point m × ℝ → Point ℓ}
    {x : Point d → Point m} {r e t : Point d → ℝ} {E₁ E₂ : Point m → ℝ}
    {k : Point m × ℝ → ℝ}
local notation "𝓘" => (fun ξ ↦ radialInterior F (fun R ↦ Y (ξ,R)) ρ (E₁ ξ) (E₂ ξ))
local notation "𝓛" => (fun ξ ↦ placedLabel S (fun R ↦ Y (ξ,R)))

/-- Proposition 6.8 (prop:return), eq:return-bad-radius.
Quantify over energy and both derivative values. The closed annulus
retains both endpoints in the exceptional set, since the interior
has empty energy fiber there. -/
theorem discarded_graph (hm : 0 < m) (hℓ : 0 < ℓ) (hY : Cap.DefGraph 𝓢 (W ×ˢ 𝔸) Y)
    (hy : MapsTo Y (W ×ˢ 𝔸) O) (hs : W ⊆ U)
    (h₁ : 𝓢.DefScalar U E₁) (h₂ : 𝓢.DefScalar U E₂)
    (hF : ∀ i, Cap.DefGraph 𝓢 (O ×ˢ Ioo 0 ρ) (singletonCoord ∘ F i))
    (hi : ∀ i, ∀ y ∈ O, ∀ s ∈ Ioo 0 ρ, S (y, F i (y, s)) = s)
    (hW : 𝓢.DefSet W) (ho : ∀ x ∈ W, IsOpen (𝓘 x))
    (hk : Cap.DefGraph 𝓢 (U ×ˢ univ) (singletonCoord ∘ k)) (γ : ℝ) :
    Return.DefProduct 𝓢 {p : Point m × ℝ | p.1 ∈ W ∧ p.2 ∈
      discardedRadii (𝓘 p.1) (𝓛 p.1) (fun e ↦ k (p.1,e)) γ (E₁ p.1) (E₂ p.1)} := by
  let u := fstCoord m 1
  let r := fun z ↦ last m 1 z 0
  have ht : Test 𝓢 (fun z ↦ u z ∈ W ∧ r z ∈ 𝔸 ∧ ¬∃ E y a b : ℝ,
      ((u z,E) ∈ U ×ˢ univ ∧ y = k (u z,E)) ∧
      (u z ∈ W ∧ (r z,E) ∈ 𝓘 (u z) ∧ a = energy (𝓛 (u z)) (r z) E ∧
        b = radial (𝓛 (u z)) (r z) E) ∧ a ≤ γ * y ∧ -γ ≤ b ∧ b ≤ γ) := by
    apply Test.conj ((first m 1).mem (Nat.succ_pos _) hm hW)
    apply Test.conj ((second m 1 0).inSet 𝓢 (convex_Icc _ _))
    apply Test.neg
    apply exists_real (Nat.succ_pos _)
    apply exists_real (Nat.succ_pos _)
    apply exists_real (Nat.succ_pos _)
    apply exists_real (Nat.succ_pos _)
    have hx := ((((first m 1).lift 1).lift 1).lift 1).lift 1
    have hr := ((((second m 1 0).lift 1).lift 1).lift 1).lift 1
    have he := (((second (m+1) 1 0).lift 1).lift 1).lift 1
    have hy' := ((second (m+2) 1 0).lift 1).lift 1
    have ha := (second (m+3) 1 0).lift 1
    have hb := second (m+4) 1 0
    apply Test.conj (band_value_test hk (Nat.succ_pos _) hx he hy')
    apply Test.conj (section_partial_test (f := 𝓛)
      (fun hd hx hr he ht ↦ section_test hm hℓ hY hy hs h₁ h₂ hF hi hd hx hr he ht)
      ho (Nat.succ_pos _) hx hr he ha hb)
    exact (ha.le ((Formula.const γ).mul hy') 𝓢).conj
      (((Formula.const (-γ)).le hb 𝓢).conj (hb.le (Formula.const γ) 𝓢))
  unfold DefProduct
  apply iff_test ht
  intro z
  constructor
  · rintro ⟨hw,hr,hnot⟩
    refine ⟨readPair z,⟨hw,hr,?_⟩,pair_read z⟩
    rintro ⟨E,⟨_,hi⟩,ha,hb⟩
    exact hnot ⟨E,_,_,_,⟨⟨hs hw,mem_univ _⟩,rfl⟩,⟨hw,hi,rfl,rfl⟩,ha,abs_le.mp hb⟩
  · rintro ⟨⟨x,R⟩,⟨hw,hr,hnot⟩,rfl⟩
    unfold u r
    rw [Cap.pair,fstCoord_concat,last_concat]
    refine ⟨hw,hr,?_⟩
    rintro ⟨E,_,_,_,⟨_,rfl⟩,⟨_,hi,rfl,rfl⟩,ha,hb⟩
    exact hnot ⟨E,⟨hi.1.2,hi⟩,ha,abs_le.mpr hb⟩

#print axioms discarded_graph

end DefinableGradient.Polar.Exclusion
