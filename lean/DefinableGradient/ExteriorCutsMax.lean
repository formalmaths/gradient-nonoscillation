module

public import DefinableGradient.ExteriorCutsScale

/-! # Taking the maximum of two accessed widths -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.Exterior
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits

variable (C : Data) {a b : Point C.m → ℝ} {l p c : ℝ} {D G : Set ℝ}

/-- Lemma 4.3 (lem:exterior, eq:exterior-max).
Equality along a late set transfers the original access thresholds. -/
theorem transfer_access (ha : a ∈ C.accessed) (hb : b ∈ C.widths) (hd : D ∈ C.𝓓)
    (he : ∀ t ∈ D, t ∈ C.𝓙 → b (C.B t) = a (C.B t)) : b ∈ C.accessed := by
  obtain ⟨l,p,hl,hp,hlp,hr⟩ := ha.2
  refine ⟨hb,l,p,hl,hp,hlp,?_⟩
  intro h
  apply hr
  refine C.time.upward (C.time.inter hd h) ?_ sdiff_subset
  rintro t ⟨ht,h₁,h₂⟩
  refine ⟨h₁,fun hh ↦ h₂ ⟨hh.1,?_⟩⟩
  rw [he t ht hh.1]
  exact hh.2

/-- Lemma 4.3 (lem:exterior, eq:exterior-max). Complete open
type selects one of the two widths for the maximum. -/
theorem maximum (ha : a ∈ C.accessed) (hb : b ∈ C.accessed) :
    (fun y ↦ max (a y) (b y)) ∈ C.accessed := by
  have hw : (fun y ↦ max (a y) (b y)) ∈ C.widths := by
    refine ⟨fun y h ↦ (ha.1.1 y h).trans_le (le_max_left _ _),?_⟩
    apply Barrier.NoReturn.combine ha.1.2 hb.1.2
      (fun x y z ↦ (x ≤ y ∧ z = y) ∨ (y ≤ x ∧ z = x))
      (fun x y z ↦ ((x.le y C.S).conj (z.eq y C.S)).disj ((y.le x C.S).conj (z.eq x C.S)))
    intro x _ r
    constructor
    · rintro (⟨h,rfl⟩|⟨h,rfl⟩)
      · exact (max_eq_right h).symm
      · exact (max_eq_left h).symm
    · rintro rfl
      exact (le_total (a x) (b x)).imp (fun h ↦ ⟨h,max_eq_right h⟩) (fun h ↦ ⟨h,max_eq_left h⟩)
  rcases (C.complete _ (le_def C ha.1 hb.1)).1 with h|h
  · exact transfer_access C hb hw h (fun _ ht _ ↦ max_eq_right ht.2.2)
  · refine transfer_access C ha hw h ?_
    intro t ht hj
    exact max_eq_left (le_of_not_ge (fun hle ↦ ht.2
      ⟨hj,(C.tube.1 (C.coords _ hj).1).1,hle⟩))

/-- Lemma 4.3 (lem:exterior, eq:exterior-filter). Intersect the
generators. The zero generator is the entire chart visit set. -/
theorem meet (ha : a ∈ insert 0 C.accessed) (hb : b ∈ insert 0 C.accessed) :
    ∃ f ∈ insert 0 C.accessed, C.cut a 1 ∩ C.cut b 1 = C.cut f 1 := by
  rcases ha with rfl|ha
  · exact ⟨b,hb,by rw [C.cut_zero]; exact inter_eq_self_of_subset_right (fun _ h ↦ h.1)⟩
  rcases hb with rfl|hb
  · exact ⟨a,Or.inr ha,by rw [C.cut_zero]; exact inter_eq_self_of_subset_left (fun _ h ↦ h.1)⟩
  refine ⟨_,Or.inr (maximum C ha hb),?_⟩
  ext t
  simp only [Data.cut,mem_inter_iff,mem_ofPred_eq,one_mul,max_le_iff]
  tauto

#print axioms transfer_access
#print axioms maximum
#print axioms meet

end DefinableGradient.Excursions.Exterior
