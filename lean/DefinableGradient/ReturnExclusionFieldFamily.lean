module

public import DefinableGradient.PolarItineraryOriginal
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), the two complete open families -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)

/-- Proposition 6.8 (prop:return), the family on U. Apply the
complete open type of B on the original chart times, as in the
family argument of Lemma 3.8(i). -/
theorem base_family (hm : 1 ≤ C.m) :
    CompleteOpenFamily (m := ⟨C.m, hm⟩) C.S C.U C.baseFamily := by
  have hB (t : ℝ) (ht : t ∈ C.𝓙) : C.B t ∈ C.U :=
    (C.tube.1 (C.coords t ht).1).1
  refine ⟨C.base.1,C.base.2,fun _ h ↦ ⟨h.1,h.2.1⟩,?_,?_,?_⟩
  · intro V hV
    change dimension V = (C.m : EReal)
    apply le_antisymm
    · apply sSup_le
      rintro _ ⟨k,i,rfl,_⟩
      have hk : k ≤ C.m := by
        simpa only [Fintype.card_fin] using! Fintype.card_le_of_embedding i
      rw [← EReal.coe_natCast,← EReal.coe_natCast]
      exact EReal.coe_le_coe_iff.mpr (by exact_mod_cast hk)
    · by_contra! hd
      have hmem := C.time.inter hV.2.2 ((C.complete V hV.2.1).2 hd)
      apply C.time.proper
      have he : (C.𝓙 ∩ C.B ⁻¹' V) ∩ (C.J \ (C.𝓙 ∩ C.B ⁻¹' V)) = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun _ ht ↦ ht.2.2 ht.1)
      exact he ▸ hmem
  · intro E hE F hF D hD hdef hsub
    refine ⟨hD,hdef,C.time.upward (C.time.inter hE.2.2 hF.2.2) ?_
      (fun _ ht ↦ C.time.domain C.visits.1 ht.1)⟩
    exact fun _ ht ↦ ⟨ht.1.1,hsub ⟨ht.1.2,ht.2.2⟩⟩
  · intro E hE hd
    rcases (C.complete E hd).1 with h | h
    · exact Or.inl ⟨hE,hd,h⟩
    · refine Or.inr ⟨sdiff_subset,C.S.difference C.base.2 hd,
        C.time.upward (C.time.inter C.visits.1 h) ?_
          (fun _ ht ↦ C.time.domain C.visits.1 ht.1)⟩
      exact fun t ht ↦ ⟨ht.1,hB t ht.1,fun he ↦ ht.2.2 ⟨ht.1,he⟩⟩

#print axioms base_family

include L in
/-- Proposition 6.8 (prop:return), the opening argument. Theorem
4.8(vi) gives the positive base dimension. Lemma 4.4(i) supplies
the complete open family on the positive cylinder. -/
theorem families :
    ∃ hm : 1 ≤ C.m,
      CompleteOpenFamily (m := ⟨C.m + 1, Nat.succ_pos _⟩) C.S C.polarDomain C.polarFamily ∧
      CompleteOpenFamily (m := ⟨C.m, hm⟩) C.S C.U C.baseFamily := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hm⟩ :=
    order_original C L
  exact ⟨hm,(polar_tests_original C).1,base_family C hm⟩

#print axioms families

end DefinableGradient.Polar.Exclusion

