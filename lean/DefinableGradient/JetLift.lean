module

public import DefinableGradient.JetSmooth

/-! # The parameter set along the physical lift -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ProfileJet
open Matrix OMinimal Formula Minimum WithLp

variable (C : Anchored)

/-- Lemma 3.15(iii) (lem:disk-jet, it:disk:admissible). The lifted jet
is in 𝓐, solves the equation and has placement Λ. -/
theorem lift_data {w} (hw : w ∈ C.W ×ˢ C.D) :
    C.ξ w ∈ parameters C.toDisk ∧ C.𝓡 (C.ξ w) = 0 ∧ placement C.toDisk (C.ξ w) = C.Λ w := by
  rcases w with ⟨y,z⟩
  obtain ⟨hx,ht⟩ := C.lift.2.2 y hw.1 z hw.2
  obtain ⟨hd,hb⟩ := C.branch y hw.1 z hw.2
  refine ⟨⟨C.lift.1 hw,hd,?_⟩,?_,?_⟩
  · rw [hx]
    exact hb
  · rw [hx]
    have h := hb.symm ▸ (mem_singleton (C.b (y,z)))
    exact h.2.2
  · rw [C.physical hw,Function.comp_apply,C.expression _ (C.lift.2.1 hw),hx,ht]
    simp only [placement,map_smul]

/-- Lemma 3.15(iii) (lem:disk-jet), both assertions on the entire
product, prior to restricting the energy. -/
theorem admissible (y) (hy : y ∈ C.W) (z) (hz : z ∈ C.D) :
    C.ξ (y, z) ∈ parameters C.toDisk ∧
      ((y, z) ∈ C.𝓞 ↔ C.ξ (y, z) ∈ valid C.toDisk) := by
  have hw : (y,z) ∈ C.W ×ˢ C.D := ⟨hy,hz⟩
  obtain ⟨ha,_,he⟩ := lift_data C hw
  refine ⟨ha,?_⟩
  rw [C.admissible,valid,mem_inter_iff,mem_inter_iff,mem_preimage,mem_preimage,he]
  exact ⟨fun h ↦ ⟨ha,h.2⟩,fun h ↦ ⟨hw,h.2⟩⟩

/-- Lemma 3.15(iv) (lem:disk-jet, eq:disk:data). Equality of the two
energies on the physical admissible set. -/
theorem energy : EqOn C.H (profile C.toDisk ∘ C.ξ) C.𝓞 := by
  intro w hw
  have h := C.energy hw
  rw [C.admissible] at hw
  rw [h,Function.comp_apply,Function.comp_apply,profile,Function.comp_apply,(lift_data C hw.1).2.2]

#print axioms lift_data
#print axioms admissible
#print axioms energy

end DefinableGradient.NormalChart.ProfileJet
