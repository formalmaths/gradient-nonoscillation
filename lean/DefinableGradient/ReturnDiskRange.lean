module

public import DefinableGradient.ReturnDiskDebit
public import DefinableGradient.ReturnDiskSupportOriginal
public import DefinableGradient.ReturnDiskDensity
public import DefinableGradient.ReturnDiskGrid

/-! # Energy bound and final restriction -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open Visits Visits.DiskWork
variable (C : DiskVisits) {W E U : Set (Point C.m)} {q p : ℕ+}
    {Z : Point C.m → Point q} {ψ : Point C.m → Point p}
    {κ ε K : ℝ} {y : Point C.m} {R : ℝ} {O : Set (Point C.m × ℝ)}
    {L : Point C.m × ℝ → Mat (C.m + 1)}
local notation "𝓘" => Icc (1 / 2 : ℝ) 1
local notation "b₀" => diskFoot C.toAnchored
local notation "u₀" => (fun x : Point C.m × ℝ ↦ (C.a (Prod.fst x))⁻¹ * Prod.snd x)
local notation "B₀" => Set.ofPred (fun z ↦ z ∈ O ∧ u₀ z ∈ Icc (3 / 5) (9 / 10))

/-- Lemma 6.5 (lem:return-work, eq:return-grid). Bound the physical
energy on the original admissible domain, for the bottom grid level. -/
theorem energy_bound : Bornology.IsBounded (C.H '' C.𝓞) := by
  apply C.flow.bounded.subset
  rintro _ ⟨w, hw, rfl⟩
  have hm : w ∈ (C.W ×ˢ C.D) ∩ C.Λ ⁻¹' C.Ω := C.admissible ▸ hw
  exact ⟨C.Λ w, hm.2, (C.energy hw).symm⟩

#print axioms energy_bound

/-- Lemma 6.5 (lem:return-work, eq:return-h). Restrict the density
graph to the final open base, keeping the whole energy axis. -/
theorem density_restrict {G : Set (Point C.m)} (hg : G ∈ C.family) (hs : G ⊆ E)
    {h : Point C.m × ℝ → ℝ} (hd : Cap.DefGraph C.S (E ×ˢ univ) (singletonCoord ∘ h)) :
    Cap.DefGraph C.S (G ×ˢ univ) (singletonCoord ∘ h) := by
  have hdG : C.S.DefSet (Cap.pair '' (G ×ˢ (univ : Set ℝ))) := by
    apply iff_test ((first C.m 1).mem (Nat.succ_pos _) C.positiveDim hg.2.1)
    intro z
    constructor
    · exact fun h ↦ ⟨readPair z, ⟨h, mem_univ _⟩, pair_read z⟩
    · rintro ⟨z, hz, rfl⟩
      rw [Cap.pair, fstCoord_concat]
      exact hz.1
  exact graph_iff.mpr (C.S.defMap_subset (Nat.succ_pos _) one_pos (graph_iff.mp hd) hdG
    (image_mono (prod_mono_left hs)))

#print axioms density_restrict

end DefinableGradient.Return.DiskWork
