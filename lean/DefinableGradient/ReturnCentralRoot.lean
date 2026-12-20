module

public import DefinableGradient.ReturnCentralRootGraph

/-! # The unique definable implicit root -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Return.Central
open OMinimal Formula Minimum Levels EnergyBands Choice

variable {m : ℕ} {S : OMinimal} {P D : Set (Point m × ℝ)} {ρ : ℝ}
  {H : (Point m × ℝ) × ℝ → ℝ} {e : Point m × ℝ → ℝ} {E : Set (Point m)}

/-- Lemma 6.4 (nri:central, eq:central-domain, eq:central-root).
The domain is open and the unique implicit solution is C² and definable.
Its graph projects to the whole domain, proving definability of that set. -/
theorem central_root (hP : IsOpen P) (hD : IsOpen D) (hd : DefProduct S D)
    (hs : D ⊆ E ×ˢ Ioo 0 1) (he : ContDiffOn ℝ 2 e (E ×ˢ Ioo 0 1))
    (hed : Cap.DefGraph S (E ×ˢ Ioo 0 1) (singletonCoord ∘ e))
    (hH : ContDiffOn ℝ 2 H (P ×ˢ Ioo 0 ρ))
    (hHd : DefHeight S (P ×ˢ Ioo 0 ρ) (singletonCoord ∘ H))
    (hp : ∀ p ∈ P, ∀ s ∈ Ioo 0 ρ, 0 < deriv (fun t ↦ H (p, t)) s) :
    let A := rootDomain P D ρ H e
    IsOpen A ∧ ∃ χ : (Point m × ℝ) × ℝ → ℝ, ContDiffOn ℝ 2 χ A ∧
      DefHeight S A (singletonCoord ∘ χ) ∧ MapsTo χ A (Ioo 0 ρ) ∧
      ∀ z ∈ A, ∀ s ∈ Ioo 0 ρ, H (z.1,s) = e (z.1.1,z.2) ↔ s = χ z := by
  intro A
  obtain ⟨ho,χ,hc,ht,hi⟩ := smooth_root hP hD hs he hH hp
  refine ⟨ho,χ,hc,height_iff.mpr ?_,ht,hi⟩
  change S.DefScalar ((tripleSplit m).symm '' A) (χ ∘ tripleSplit m)
  apply scalar_of_test
  apply iff_test (root_test hd hs hed hHd)
  intro x
  let u := fstCoord (m+1+1) 1 x
  let z := tripleSplit m u
  let s := last (m+1+1) 1 x 0
  have heq : u ∈ (tripleSplit m).symm '' A ↔ z ∈ A := by
    constructor
    · rintro ⟨w,hw,h⟩
      unfold z
      rwa [← h,ContinuousLinearEquiv.apply_symm_apply]
    exact fun hz ↦ ⟨z,hz,(tripleSplit m).symm_apply_apply u⟩
  change (z.1 ∈ P ∧ (z.1.1,z.2) ∈ D ∧ s ∈ Ioo 0 ρ ∧ H (z.1,s) = e (z.1.1,z.2)) ↔
    u ∈ (tripleSplit m).symm '' A ∧ s = χ z
  rw [heq]
  constructor
  · rintro ⟨hp,hd,hs,he⟩
    have hz : z ∈ A := ⟨hp,hd,s,hs,he⟩
    exact ⟨hz,(hi _ hz _ hs).mp he⟩
  · rintro ⟨hz,h⟩
    have hs : s ∈ Ioo 0 ρ := h.symm ▸ ht hz
    exact ⟨hz.1,hz.2.1,hs,(hi _ hz _ hs).mpr h⟩

#print axioms central_root

end DefinableGradient.Return.Central
