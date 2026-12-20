module

public import DefinableGradient.SphereFieldOriginal
public import DefinableGradient.WorkOrderOriginal
public import DefinableGradient.VisitWorkChoice

/-! # The polar family on the small cylinder -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.ExteriorOrder
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {O : Set (Point (C.m + 1))} {s t : ℝ}

/-- Theorem 4.8 (nri:polar). The restricted polar family 𝔅 of the proof. -/
def family := {E ∈ C.polarFamily | E ⊆ smallDomain C}

/-- Theorem 4.8 (nri:polar), first argument. The small cylinder is an
open member of the polar family, also over the point base. -/
theorem small : smallDomain C ∈ C.polarFamily ∧ IsOpen (smallDomain C) := by
  have ht : Continuous (fun z : Point (C.m + 1) ↦ z (Fin.last C.m)) :=
    (splitHomeo C.m).symm.continuous.snd
  exact ⟨Comparison.radius_member C one_pos,
    (PolarTests.domain_data C).1.inter (isOpen_Iio.preimage ht)⟩

/-- Theorem 4.8 (nri:polar). Restrict the dichotomy of Lemma 4.4
to the small cylinder. -/
theorem complete :
    CompleteOpenFamily (m := ⟨C.m + 1, Nat.succ_pos _⟩) C.S (smallDomain C) (family C) := by
  have ht := (polar_tests_original C).1
  obtain ⟨ho,hO⟩ := small C
  refine ⟨hO,ho.2.1,fun _ h ↦ ⟨h.2,h.1.2.1⟩,fun _ h ↦ ht.full _ h.1,?_,?_⟩
  · intro E he F hf D hd hD hs
    exact ⟨ht.supersets E he.1 F hf.1 D (hd.trans ho.1) hD hs,hd⟩
  · intro E he hd
    rcases ht.choice E (he.trans ho.1) hd with h | h
    · exact Or.inl ⟨h,he⟩
    · have hh : smallDomain C ∩ (C.polarDomain \ E) = smallDomain C \ E := by
        ext y
        exact ⟨fun hy ↦ ⟨hy.1,hy.2.2⟩,fun hy ↦ ⟨hy.1,ho.1 hy.1,hy.2⟩⟩
      exact Or.inr ⟨hh ▸ ht.inter_mem ho h,sdiff_subset⟩

/-- Theorem 4.8 (nri:polar). Substitute the actual radius a in
the slow variation conclusion of Lemma 4.4. -/
theorem slow (hO : O ∈ family C) (ho : IsOpen O) (g : Point (C.m + 1) → ℝ)
    (hb : Bornology.IsBounded (g '' O)) (hd : C.S.DefScalar O g) (hg : ContDiffOn ℝ 1 g O) :
    FamilyLittleO (m := ⟨C.m + 1, Nat.succ_pos _⟩) (n := 0) (family C) O
      (fun y ↦ L.a y • fderiv ℝ g y) (fun _ ↦ 1) := by
  intro ε hε
  obtain ⟨V,hv,hh⟩ := (polar_tests_original C).2.2 O hO.1 ho g hb hd hg ε hε
  refine ⟨V ∩ O,⟨(polar_tests_original C).1.inter_mem hv hO.1,inter_subset_right.trans hO.2⟩,?_⟩
  intro y hy h
  dsimp only
  rw [L.radius _ (hO.1.1 hy)]
  exact hh y hy h.1

#print axioms family
#print axioms small
#print axioms complete
#print axioms slow

end DefinableGradient.Polar.ExteriorOrder
