module

public import DefinableGradient.AnnularInterior
import Mathlib.Tactic.Linarith

/-!
# The compact interior cover in Proposition 7.3

Use both one-sided indicator decisions at each point, then take the finite
subcover of eq:end-cover. Each open interval contributes at most three pieces.
-/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient
namespace Annular

variable {P H I R : Set ℝ} {m : ℕ} {θ : ℝ → Point m} {A : Set (Point m)}

/-- Proposition 7.3(iii) (nri:annular). Membership in the restricted inverse
image is equivalent to the indicator having value one at a time in I. -/
theorem mem_target {t : ℝ} (ht : t ∈ I) :
    t ∈ I ∩ θ ⁻¹' A ↔ Blocks.hit θ A t = 1 := by
  by_cases h : θ t ∈ A
  · simp [Blocks.hit, ht, h]
  · simp [Blocks.hit, ht, h]

/-- Proposition 7.3(iii) (nri:annular). Where membership on a convex interval
is constant, the intersection is the entire interval or the empty set. -/
theorem constant_inter {p : Prop} (h : ∀ t ∈ R, t ∈ P ↔ p) : P ∩ R = ∅ ∨ P ∩ R = R := by
  by_cases hp : p
  · exact Or.inr (inter_eq_self_of_subset_right fun t ht ↦ (h t ht).mpr hp)
  · exact Or.inl (eq_empty_of_forall_notMem fun t ht ↦ hp ((h t ht.2).mp ht.1))

/-- Proposition 7.3(iii) (nri:annular), eq:end-cover. Take the smaller of the
two positive radii. The intersections on both punctured sides are convex. -/
theorem split_neighborhood {q : ℝ}
    (hs : ∀ η : ℝ, IsSign η → ∃ b : ℝ, 0 < b ∧ ∃ e ∈ ({0, 1} : Set ℕ), ∀ t : ℝ,
      0 < η * (q - t) → η * (q - t) < b → (t ∈ P ↔ e = 1)) :
    ∃ r : ℝ, 0 < r ∧ Convex ℝ (P ∩ Ioo (q - r) q) ∧ Convex ℝ (P ∩ Ioo q (q + r)) := by
  obtain ⟨a, ha, e, _, he⟩ := hs 1 (Or.inr rfl)
  obtain ⟨b, hb, f, _, hf⟩ := hs (-1) (Or.inl rfl)
  let r := min a b
  have hra : r ≤ a := min_le_left _ _
  have hrb : r ≤ b := min_le_right _ _
  refine ⟨r, lt_min ha hb, ?_, ?_⟩
  · have hl : ∀ t ∈ Ioo (q - r) q, t ∈ P ↔ e = 1 := by
      rintro t ⟨ht, ht'⟩
      exact he t (by linarith) (by linarith)
    rcases constant_inter hl with h | h
    · rw [h]
      exact convex_empty
    · rw [h]
      exact convex_Ioo _ _
  · have hr : ∀ t ∈ Ioo q (q + r), t ∈ P ↔ f = 1 := by
      rintro t ⟨ht, ht'⟩
      exact hf t (by linarith) (by linarith)
    rcases constant_inter hr with h | h
    · rw [h]
      exact convex_empty
    · rw [h]
      exact convex_Ioo _ _

/-- Proposition 7.3(iii) (nri:annular). A convex set alone is a finite union. -/
theorem single_piece (hc : Convex ℝ P) : FiniteConvexUnion P :=
  ⟨{P}, finite_singleton _, fun _ hC ↦ (mem_singleton_iff.mp hC).symm ▸ hc, sUnion_singleton _⟩

/-- Proposition 7.3(iii) (nri:annular). Combine two finite families of pieces. -/
theorem union_pieces (hp : FiniteConvexUnion P) (hr : FiniteConvexUnion R) :
    FiniteConvexUnion (P ∪ R) := by
  obtain ⟨A, ha, ca, rfl⟩ := hp
  obtain ⟨B, hb, cb, rfl⟩ := hr
  exact ⟨A ∪ B, ha.union hb, fun C hc ↦ hc.elim (ca C) (cb C), sUnion_union _ _⟩

/-- Proposition 7.3(iii) (nri:annular). Assemble finite unions for any finite
index set, used first with the cover, then with the signs. -/
theorem indexed_pieces {α : Type*} {B : Set α} (hb : B.Finite) (E : α → Set ℝ)
    (h : ∀ i ∈ B, FiniteConvexUnion (E i)) : FiniteConvexUnion (⋃ i ∈ B, E i) := by
  induction B, hb using Set.Finite.induction_on with
  | empty =>
    rw [biUnion_empty]
    exact single_piece convex_empty
  | @insert i B _ _ ih =>
    rw [biUnion_insert]
    exact union_pieces (h i (mem_insert _ _)) (ih fun j hj ↦ h j (mem_insert_of_mem _ hj))

#print axioms mem_target
#print axioms constant_inter
#print axioms split_neighborhood
#print axioms single_piece
#print axioms union_pieces
#print axioms indexed_pieces


/-- Proposition 7.3(iii) (nri:annular). A member of the cover contributes
the two punctured sides and possibly the center. -/
theorem three_pieces {q r : ℝ} (hr : 0 < r) (hc : Convex ℝ H)
    (hl : Convex ℝ (P ∩ Ioo (q - r) q)) (hu : Convex ℝ (P ∩ Ioo q (q + r))) :
    ∃ D : Set (Set ℝ), D.Finite ∧ D.ncard ≤ 3 ∧ (∀ C ∈ D, C ⊆ H ∧ Convex ℝ C) ∧
      ⋃₀ D = (P ∩ H) ∩ Ioo (q - r) (q + r) := by
  let L := (P ∩ Ioo (q - r) q) ∩ H
  let C := (P ∩ {q}) ∩ H
  let R := (P ∩ Ioo q (q + r)) ∩ H
  have hm : Convex ℝ (P ∩ {q}) := (subsingleton_singleton.anti inter_subset_right).convex
  refine ⟨{L, C, R}, ((finite_singleton R).insert C).insert L, ?_, ?_, ?_⟩
  · have h1 := ncard_insert_le L ({C, R} : Set (Set ℝ))
    have h2 := ncard_insert_le C ({R} : Set (Set ℝ))
    rw [ncard_singleton] at h2
    exact h1.trans (Nat.add_le_add_right h2 _)
  · rintro _ (rfl | rfl | h)
    · exact ⟨inter_subset_right, hl.inter hc⟩
    · exact ⟨inter_subset_right, hm.inter hc⟩
    · rw [mem_singleton_iff.mp h]
      exact ⟨inter_subset_right, hu.inter hc⟩
  · rw [sUnion_insert, sUnion_insert, sUnion_singleton]
    ext t
    constructor
    · rintro (⟨⟨hp, h1, h2⟩, ht⟩ | ⟨⟨hp, hq⟩, ht⟩ | ⟨⟨hp, h1, h2⟩, ht⟩)
      · exact ⟨⟨hp, ht⟩, h1, by linarith⟩
      · have : t = q := hq
        exact ⟨⟨hp, ht⟩, by linarith, by linarith⟩
      · exact ⟨⟨hp, ht⟩, by linarith, h2⟩
    · rintro ⟨⟨hp, ht⟩, h1, h2⟩
      rcases lt_trichotomy t q with h | h | h
      · exact Or.inl ⟨⟨hp, h1, h⟩, ht⟩
      · exact Or.inr (Or.inl ⟨⟨hp, h⟩, ht⟩)
      · exact Or.inr (Or.inr ⟨⟨hp, h, h2⟩, ht⟩)

/-- Proposition 7.3(iii) (nri:annular), eq:end-cover. The compact interval H
has a finite subcover by symmetric open intervals from the two-sided decisions. -/
theorem compact_pieces (hk : IsCompact H) (hc : Convex ℝ H)
    (hs : ∀ q ∈ H, ∀ η : ℝ, IsSign η → ∃ b : ℝ, 0 < b ∧ ∃ e ∈ ({0, 1} : Set ℕ),
      ∀ t : ℝ, 0 < η * (q - t) → η * (q - t) < b → (t ∈ P ↔ e = 1)) :
    FiniteConvexUnion (P ∩ H) := by
  let V := {a : ℝ × ℝ | a.1 ∈ H ∧ 0 < a.2 ∧ Convex ℝ (P ∩ Ioo (a.1 - a.2) a.1) ∧
    Convex ℝ (P ∩ Ioo a.1 (a.1 + a.2))}
  let N := fun a : ℝ × ℝ ↦ Ioo (a.1 - a.2) (a.1 + a.2)
  have hcover : H ⊆ ⋃ a ∈ V, N a := by
    intro q hq
    obtain ⟨r, hr, hl, hu⟩ := split_neighborhood (hs q hq)
    exact mem_iUnion₂.mpr ⟨(q, r), ⟨hq, hr, hl, hu⟩, sub_lt_self q hr, lt_add_of_pos_right q hr⟩
  obtain ⟨W, hw, hfin, hwc⟩ := hk.elim_finite_subcover_image (b := V)
    (c := N) (fun _ _ ↦ isOpen_Ioo) hcover
  have he : P ∩ H = ⋃ a ∈ W, (P ∩ H) ∩ N a := by
    ext t
    constructor
    · intro ht
      obtain ⟨a, ha, hta⟩ := mem_iUnion₂.mp (hwc ht.2)
      exact mem_iUnion₂.mpr ⟨a, ha, ht, hta⟩
    · intro ht
      obtain ⟨_, _, h, _⟩ := mem_iUnion₂.mp ht
      exact h
  rw [he]
  apply indexed_pieces hfin
  intro a ha
  obtain ⟨_, hr, hl, hu⟩ := hw ha
  obtain ⟨D, hd, _, hdc, hde⟩ := three_pieces hr hc hl hu
  exact ⟨D, hd, fun C hC ↦ (hdc C hC).2, hde⟩

#print axioms three_pieces
#print axioms compact_pieces

end Annular
end DefinableGradient
