module

public import DefinableGradient.ReturnCentralRootLocal

/-! # Uniqueness and regularity of the implicit root -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Return.Central
open OMinimal Formula Minimum Levels EnergyBands Choice

variable {m : ℕ} {S : OMinimal} {P D : Set (Point m × ℝ)} {ρ : ℝ}
  {H : (Point m × ℝ) × ℝ → ℝ} {e : Point m × ℝ → ℝ} {E : Set (Point m)}

/-- Lemma 6.4 (nri:central, eq:central-domain, eq:central-root). The
positive label derivative implies strict increase by the mean value theorem.
It thus identifies each local solution with the unique global selection. -/
theorem smooth_root (hP : IsOpen P) (hD : IsOpen D) (hs : D ⊆ E ×ˢ Ioo 0 1)
    (he : ContDiffOn ℝ 2 e (E ×ˢ Ioo 0 1))
    (hH : ContDiffOn ℝ 2 H (P ×ˢ Ioo 0 ρ))
    (hp : ∀ p ∈ P, ∀ s ∈ Ioo 0 ρ, 0 < deriv (fun t ↦ H (p, t)) s) :
    let A := rootDomain P D ρ H e
    IsOpen A ∧ ∃ χ : (Point m × ℝ) × ℝ → ℝ, ContDiffOn ℝ 2 χ A ∧
      MapsTo χ A (Ioo 0 ρ) ∧ ∀ z ∈ A, ∀ s ∈ Ioo 0 ρ,
        H (z.1,s) = e (z.1.1,z.2) ↔ s = χ z := by
  classical
  intro A
  have hm (p) (hz : p ∈ P) : StrictMonoOn (fun s ↦ H (p,s)) (Ioo 0 ρ) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (hH.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht ↦ ⟨hz,ht⟩))
    exact fun s hs ↦ hp p hz s (interior_subset hs)
  have hh (z) (hz : z ∈ A) := local_root hP hD hs he hH hp hz
  have ho : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨ψ,_,hψ⟩ := hh z hz
    exact hψ.mono fun _ h ↦ h.1
  choose! χ ht hχ using (fun z (hz : z ∈ A) ↦ hz.2.2)
  have hi (z) (hz : z ∈ A) (s) (hs : s ∈ Ioo 0 ρ) :
      H (z.1,s) = e (z.1.1,z.2) ↔ s = χ z :=
    ⟨fun h ↦ (hm z.1 hz.1).injOn hs (ht z hz) (h.trans (hχ z hz).symm),
      fun h ↦ h.symm ▸ hχ z hz⟩
  refine ⟨ho,χ,?_,fun z hz ↦ ht z hz,hi⟩
  intro z hz
  obtain ⟨ψ,hψ,hL⟩ := hh z hz
  exact (hψ.congr_of_eventuallyEq
    (hL.mono fun w hw ↦ ((hi w hw.1 _ hw.2.1).mp hw.2.2).symm)).contDiffWithinAt

#print axioms smooth_root

end DefinableGradient.Return.Central
