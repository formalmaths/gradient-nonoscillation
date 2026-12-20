module

public import DefinableGradient.ExteriorCutsIntermediate

/-! # Uniform cuts and scale invariance of access -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.Exterior
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits

variable (C : Data) {a b : Point C.m → ℝ} {l p c : ℝ} {D G : Set ℝ}

/-- Lemma 4.3 (lem:exterior, eq:exterior-no-cut).
Failure of both uniform alternatives gives endpoints for an
intermediate annulus, contradicting nonaccess. -/
theorem no_cut (ha : a ∈ C.widths) (hn : a ∉ C.accessed) :
    (∀ c : ℝ, 0 < c → C.cut a c ∈ C.𝓓) ∨ (∀ c : ℝ, 0 < c → C.J \ C.cut a c ∈ C.𝓓) := by
  by_cases h : ∀ c : ℝ, 0 < c → C.cut a c ∈ C.𝓓
  · exact Or.inl h
  push Not at h
  obtain ⟨p,hp,hcut⟩ := h
  right
  intro l hl
  by_contra hbad
  have hle : C.cut a (l+p) ⊆ C.cut a p := by
    intro t ht
    have hpos := ha.1 _ (C.tube.1 (C.coords _ ht.1).1).1
    exact ⟨ht.1,(mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hl.le) hpos.le).trans ht.2⟩
  exact hn (intermediate C ha hl (add_pos hl hp) (lt_add_of_pos_right _ hp) hbad
    (fun hh ↦ hcut (C.time.upward hh hle (fun _ h ↦ C.time.domain C.visits.1 h.1)))).2

/-- Lemma 4.3(iii) (lem:exterior, eq:exterior-max).
Dividing both access thresholds by c leaves the recurrent set unchanged. -/
theorem scale (ha : a ∈ C.accessed) (hc : 0 < c) :
    (fun y ↦ c * a y) ∈ C.accessed := by
  obtain ⟨l,p,hl,hp,hlp,hr⟩ := ha.2
  refine ⟨⟨fun y h ↦ mul_pos hc (ha.1.1 y h),?_⟩,l/c,p/c,div_pos hl hc,div_pos hp hc,
    (div_lt_div_iff_of_pos_right hc).mpr hlp,?_⟩
  · exact Barrier.NoReturn.combine ha.1.2 ha.1.2 (fun x _ r ↦ r = c * x)
      (fun x _ r ↦ r.eq ((Formula.const c).mul x) C.S) (fun _ _ _ ↦ Iff.rfl)
  · simpa only [← mul_assoc,div_mul_cancel₀ _ hc.ne'] using hr

/-- Lemma 4.3 (lem:exterior, eq:exterior-max). The comparison
of two positive widths is a definable test on the original base. -/
theorem le_def (ha : a ∈ C.widths) (hb : b ∈ C.widths) :
    C.S.DefSet {y ∈ C.U | a y ≤ b y} := by
  rcases Nat.eq_zero_or_pos C.m with h|h
  · have hz {n : ℕ} (hn : n = 0) (E : Set (Point n)) : C.S.DefSet E := by
      subst n
      exact C.S.all_zero E
    exact hz h _
  have hpos := Nat.add_pos_left h 2
  have ht := exists_point h (by decide : 0 < 2) (P := fun y v ↦
    (y ∈ C.U ∧ v 0 = a y) ∧ (y ∈ C.U ∧ v 1 = b y) ∧ v 0 ≤ v 1)
    ((ScalarCounts.value_test hpos ha.2 (first C.m 2) (second C.m 2 0)).conj
      ((ScalarCounts.value_test hpos hb.2 (first C.m 2) (second C.m 2 1)).conj
        ((second C.m 2 0).le (second C.m 2 1) C.S)))
  apply iff_test ht
  intro y
  constructor
  · rintro ⟨v,⟨hy,h₁⟩,⟨_,h₂⟩,hle⟩
    exact ⟨hy,h₁.symm.trans_le (hle.trans_eq h₂)⟩
  · rintro ⟨hy,h'⟩
    exact ⟨WithLp.toLp 2 ![a y,b y],⟨hy,rfl⟩,⟨hy,rfl⟩,h'⟩

#print axioms no_cut
#print axioms scale
#print axioms le_def

end DefinableGradient.Excursions.Exterior
