module

public import DefinableGradient.ExceptionalProfileReference

/-! # Finitely many exceptional points -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Matrix OMinimal Formula Minimum Time FrameRows

open ExceptionalProfile Visits

/-- Lemma 3.35 (nri:r3:good), finitely many exceptional points.
Use the same limiting matrix in all three conclusions. The finite-set
argument applies the previous rank bound on the newly constructed reference. -/
theorem finite_exceptional_original : FiniteExceptionalStatement := by
  intro C _ j hj hjk hrank K hK 𝓐 hpart hfin hdef b ζ hx u S L v hv
  obtain ⟨A,H,hH,hdet,hlim,ha⟩ := profiles C hK hx hv
  obtain ⟨Γ,hΓ,hfinite,hpieces⟩ :=
    Exceptional.finite_exceptions_of_lift (L := disk C K) hrank hpart hfin hdef
      (profile C) K hjk A hdet (fun _ _ _ hs ↦ ExceptionalProfile.lift C hjk hH hx hv ha hs)
  refine ⟨A,Γ,hΓ,hfinite,⟨hdet,hlim⟩,?_,hpieces⟩
  intro ε hε
  obtain ⟨D,hD,hg,h⟩ := ha _ hε
  exact ⟨D,hD,fun _ ht ↦ ⟨C.time.domain hD ht.1,(hg ht).2.1⟩,
    fun t ht ↦ (h t ht).2.2⟩

#check @finite_exceptional_original
#print axioms finite_exceptional_original

end DefinableGradient.NormalChart
