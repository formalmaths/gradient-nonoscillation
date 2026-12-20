module

public import DefinableGradient.ReturnExclusionRootInteriorTest
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), the two radial derivatives and the restricted graphs -/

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

variable {𝓢 : OMinimal} {m : ℕ} {W : Set (Point m)} {Y : Point m × ℝ → Point ℓ}

/-- Proposition 6.8 (prop:return), eq:return-interior. At a fixed
point of the base, the two-coordinate domain and graph of Υ are
definable in the exact coordinate convention of Lemma 6.3. -/
theorem interior_def (hℓ : 0 < ℓ) (hY : Cap.DefGraph 𝓢 (W ×ˢ 𝔸) Y)
    (hm : MapsTo Y (W ×ˢ 𝔸) O)
    (hF : ∀ i, Cap.DefGraph 𝓢 (O ×ˢ Ioo 0 ρ) (singletonCoord ∘ F i))
    (hi : ∀ i, ∀ y ∈ O, ∀ s ∈ Ioo 0 ρ, S (y, F i (y, s)) = s)
    {x : Point m} (hx : x ∈ W) :
    let f := fun R ↦ Y (x,R)
    let A := radialInterior F f ρ α β
    𝓢.DefSet (coords '' A) ∧
      𝓢.DefSet ((fun z ↦ concatenate (coords z) (singletonCoord (placedLabel S f z))) '' A) := by
  intro f A
  have h (d : ℕ) (hd : 0 < d) {r e t : Point d → ℝ} (hr : Term r) (he : Term e)
      (ht : Term t) : Test 𝓢 (fun z ↦ (r z,e z) ∈ A ∧ t z = placedLabel S f (r z,e z)) :=
    iff_test (interior_test (α := α) (β := β) (x := fun _ ↦ x) hℓ hY hm hF hi hd
      (fun i ↦ Formula.const (x i)) hr he ht) (fun z ↦ and_iff_right hx)
  have hd : Test 𝓢 (fun z : Point 2 ↦ ∃ t : ℝ, (z 0,z 1) ∈ A ∧
      t = placedLabel S f (z 0,z 1)) := exists_real (by decide) (h _ (by decide)
        (first 2 1 0) (first 2 1 1) (second 2 1 0))
  have he (z : Point 2) : coords (z 0,z 1) = z := by ext i; fin_cases i <;> rfl
  constructor
  · apply iff_test hd
    intro z
    constructor
    · exact fun ⟨_,hz,_⟩ ↦ ⟨_,hz,he z⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨_,hp,rfl⟩
  · apply iff_test (h _ (by decide) (first 2 1 0) (first 2 1 1) (second 2 1 0))
    intro z
    constructor
    · rintro ⟨hz,hval⟩
      refine ⟨_,hz,?_⟩
      have hs : singletonCoord (last 2 1 z 0) = last 2 1 z := by
        ext i
        rw [Fin.fin_one_eq_zero i]
        rfl
      dsimp only
      rw [← hval,hs,he,split_coords]
    · rintro ⟨p,hp,rfl⟩
      rw [fstCoord_concat,last_concat]
      exact ⟨hp,rfl⟩

#print axioms interior_def

/-- Proposition 6.8 (prop:return), the density graph on the energy
interval, used when invoking Lemma 6.3 after eq:return-count-R. -/
theorem density_def {k : Point m × ℝ → ℝ} {x : Point m} (hx : x ∈ W)
    (hk : Cap.DefGraph 𝓢 (W ×ˢ univ) (singletonCoord ∘ k)) :
    𝓢.DefSet ((fun E ↦ coords (E,k (x,E))) '' Ioo α β) := by
  have h := band_value_test (x := fun _ ↦ x) hk (by decide : 0 < 2)
    (fun i ↦ Formula.const (x i)) (coord 0) (coord 1)
  apply iff_test (((coord (0 : Fin 2)).inSet 𝓢 (convex_Ioo α β)).conj h)
  intro z
  constructor
  · rintro ⟨hz,_,he⟩
    have he' : z 1 = k (x,z 0) := he
    refine ⟨z 0,hz,?_⟩
    dsimp only
    rw [← he']
    ext i
    fin_cases i <;> rfl
  · rintro ⟨e,he,rfl⟩
    exact ⟨he,⟨hx,mem_univ _⟩,rfl⟩

#print axioms density_def

/-- Proposition 6.8 (prop:return), eq:return-two-derivatives. The
placement varies in R alone. Apply eq:return-inverse-gradient on the
band and compose its base covector with the radial velocity. -/
theorem two_derivatives {g : Point ℓ × ℝ → ℝ}
    (ho : IsOpen O) (hζ : ContDiffOn ℝ 2 ζ 𝔸₀) (hR : R ∈ 𝔸₀)
    (hc : ContDiffOn ℝ 2 g (O ×ˢ Ioo 0 ρ))
    (hm : ∀ y ∈ O, ∀ s ∈ Ioo 0 ρ, (y, g (y, s)) ∈ Z)
    (hi : ∀ y ∈ O, ∀ s ∈ Ioo 0 ρ,
      0 < deriv (fun t ↦ g (y, t)) s ∧ S (y, g (y, s)) = s)
    {y : Point ℓ} (hy : y ∈ O) (he : y = ζ R) (hs : s ∈ Ioo 0 ρ) (hf : g (y, s) = E) :
    (y, E) ∈ smoothDomain Z S ∧ placedLabel S ζ (R, E) = s ∧
    energy (placedLabel S ζ) R E = (deriv (fun t ↦ g (y, t)) s)⁻¹ ∧
    radial (placedLabel S ζ) R E = -(fderiv ℝ (fun x ↦ g (x, s)) y (deriv ζ R)) /
      deriv (fun t ↦ g (y, t)) s := by
  subst y
  obtain ⟨hd,hv,hg⟩ := inverse_gradient ho hc hm hi hy hs hf.symm
  have hdiff := (hζ.contDiffAt (isOpen_Ioo.mem_nhds hR)).differentiableAt (by norm_num)
  have hlabel : DifferentiableAt ℝ (fun x ↦ S (x,E)) (ζ R) := by
    obtain ⟨⟨B,_,hb,hmem,hl⟩,_⟩ := smoothDomain_mem.mp hd
    exact ((hl.contDiffAt (hb.mem_nhds hmem)).differentiableAt (by norm_num)).comp
      (f := fun x ↦ (x,E)) _ (differentiableAt_id.prodMk (differentiableAt_const _))
  have hh := hlabel.hasFDerivAt.comp_hasDerivAt R hdiff.hasDerivAt
  refine ⟨hd,?_,eq_inv_of_mul_eq_one_left hv,?_⟩
  · exact hf ▸ (hi _ hy _ hs).2
  · change deriv ((fun x ↦ S (x,E)) ∘ ζ) R = _
    rw [hh.deriv,hg,div_eq_mul_inv]
    change -(deriv (fun t ↦ g (ζ R,t)) s)⁻¹ * fderiv ℝ (fun x ↦ g (x,s)) (ζ R) (deriv ζ R) = _
    ring

#print axioms two_derivatives

end DefinableGradient.Polar.Exclusion
