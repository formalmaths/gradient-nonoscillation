module

public import DefinableGradient.ReturnExclusionRootInteriorData
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), the two multiplicities for the placed label -/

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

/-- Proposition 6.8 (prop:return), eq:return-count-E. At a fixed
label every energy comes from the evaluation of one of the bands
at that same label. -/
theorem count_energy (hj : j ≤ n.val) (hR : R ∈ 𝔸₀) (hm : MapsTo ζ 𝔸₀ O)
    (hi : ∀ i, ∀ y ∈ O, ∀ t ∈ Ioo 0 ρ, S (y, F i (y, t)) = t) :
    {t ∈ {e ∈ Ioo α β | (R,e) ∈ radialInterior F ζ ρ α β} |
      placedLabel S ζ (R,t) = s}.encard ≤ n.val := by
  let v := fun i ↦ F i (ζ R,s)
  have hsub : {t ∈ {e ∈ Ioo α β | (R,e) ∈ radialInterior F ζ ρ α β} |
      placedLabel S ζ (R,t) = s} ⊆ v '' univ := by
    rintro e ⟨⟨_,he⟩,hs⟩
    obtain ⟨i,t,ht,hf⟩ := mem_iUnion.mp he.2
    change F i (ζ R,t) = e at hf
    have hts : t = s :=
      (hi i _ (hm hR) t ht).symm.trans ((congrArg (fun E ↦ S (ζ R,E)) hf).trans hs)
    exact ⟨i,mem_univ _,by unfold v; rw [← hts]; exact hf⟩
  refine (encard_mono hsub).trans ((encard_image_le _ _).trans ?_)
  simpa only [encard_univ,ENat.card_eq_coe_fintype_card,Fintype.card_fin] using
    (show ENat.card (Fin j) ≤ n.val by simpa using hj)

#print axioms count_energy

variable (D : CapData) {ν : Point D.C.k × ℝ} {π : Point D.C.m × ℝ × Point D.C.m}
    {q : AtlasInput D → ℝ} {Y : ℝ → Point (D.C.m + 1)}
    {A : Set (ℝ × ℝ)}

/-- Proposition 6.8 (prop:return), eq:return-count-R. A noncritical
solution gives a local left inverse by the inverse function theorem.
The radial root identity holds throughout an open interval about
the solution, so the solution is isolated in the original cap
and root fiber, even before imposing the energy interval. -/
theorem count_radius (ho : IsOpen A)
    (hc : ContDiffOn ℝ 1 (placedLabel (fun z ↦ q (ν, z)) Y) A)
    (hm : ∀ z ∈ A, (Y z.1, z.2) ∈ smoothSlice D q ν)
    (hroot : ∀ r ∈ 𝔸₀, r ∈ uniqueRadii D.C π ∧ Y r = rootPoint D.C π r)
    (hN : (iso {r ∈ radialDomain D q ν π E | q (ν, rootPoint D.C π r,E) = s}).encard ≤ N.val) :
    let f := placedLabel (fun z ↦ q (ν, z)) Y
    {r ∈ {v ∈ 𝔸₀ | (v,E) ∈ A} | f (r,E) = s ∧ radial f r E ≠ 0}.encard ≤ N.val := by
  intro f
  apply le_trans _ hN
  apply encard_mono
  rintro r ⟨⟨hr,ha⟩,hs,hne⟩
  have hc' : ContDiffAt ℝ 1 (fun t ↦ f (t,E)) r :=
    (hc.contDiffAt (ho.mem_nhds ha)).comp (f := fun t ↦ (t,E)) _
      (contDiffAt_id.prodMk contDiffAt_const)
  have hi := (hc'.hasStrictDerivAt_deriv one_ne_zero).eventually_left_inverse hne
  apply mem_iso.mpr
  constructor
  · obtain ⟨hu,he⟩ := hroot r hr
    refine ⟨⟨⟨Ioo_subset_Icc_self hr,hu⟩,?_⟩,?_⟩
    · rw [← he]
      exact hm _ ha
    · rw [← he]
      exact hs
  · filter_upwards [isOpen_Ioo.mem_nhds hr,hi] with v hv hh
    intro h
    have he : f (v,E) = f (r,E) := by
      change q (ν,Y v,E) = _
      rw [(hroot _ hv).2]
      exact h.2.trans hs.symm
    rw [he,hi.self_of_nhds] at hh
    exact hh.symm

#print axioms count_radius

end DefinableGradient.Polar.Exclusion
