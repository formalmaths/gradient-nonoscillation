module

public import DefinableGradient.CoverOpenBandsFrontier
public import DefinableGradient.ScalarCollar
import Mathlib.Order.Fin.Tuple

/-! # Ordered sections for finite vertical fibers of a given cardinality -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.ScalarCounts
open OMinimal Formula Minimum Cover

variable {S : OMinimal} {m : ℕ} {B : Point m → Set ℝ}

/-- Lemma 2.39 (lem:scalar-crossing), the base over which at least one
vertical endpoint occurs is definable by projection. -/
theorem nonempty_base_def (hm : 0 < m) (hd : ScalarFamily S B) :
    S.DefSet {x | (B x).Nonempty} := by
  apply exists_real hm (P := fun x t ↦ t ∈ B x)
  exact hd.test (Nat.succ_pos _) (first m 1) (second m 1 0)

/-- Lemma 2.39 (lem:scalar-crossing), ordered enumeration in the cylindrical
decomposition. The base with exactly N endpoints is definable. The N sections
on that base are obtained by successively taking the least endpoint. -/
theorem cardinality_sections (hm : 0 < m) (hd : ScalarFamily S B)
    (hfin : ∀ x, (B x).Finite) (N : ℕ) :
    S.DefSet {x | (B x).ncard = N} ∧
    ∃ f : Fin N → Point m → ℝ, (∀ i, S.DefScalar univ (f i)) ∧
      ∀ x, (B x).ncard = N →
        StrictMono (fun i ↦ f i x) ∧ range (fun i ↦ f i x) = B x := by
  induction N generalizing B with
  | zero =>
    constructor
    · apply iff_test (show Test S (fun x ↦ ¬ (B x).Nonempty) from
        (show Test S (fun x ↦ (B x).Nonempty) from nonempty_base_def hm hd).neg)
      intro x
      rw [ncard_eq_zero (hfin x),not_nonempty_iff_eq_empty]
    · refine ⟨Fin.elim0,fun i ↦ Fin.elim0 i,?_⟩
      intro x hx
      exact ⟨fun {i} ↦ Fin.elim0 i,by rw [(ncard_eq_zero (hfin x)).mp hx]; simp⟩
  | succ N ih =>
    obtain ⟨g,hg,hleast⟩ := hd.first_value hm hfin
    let R := fun x ↦ B x \ {g x}
    obtain ⟨hlev,f,hf,horder⟩ := ih (hd.erase hm hg) (fun x ↦ (hfin x).sdiff)
    have hcard (x : Point m) (h : (B x).Nonempty) :
        (R x).ncard = (B x).ncard - 1 := ncard_sdiff_singleton_of_mem ((hleast x).1 h).1
    have heq (x : Point m) :
        (B x).Nonempty ∧ (R x).ncard = N ↔ (B x).ncard = N + 1 := by
      constructor
      · rintro ⟨hn,hr⟩
        rw [hcard x hn] at hr
        have hp := (ncard_pos (hfin x)).mpr hn
        omega
      · intro hx
        have hn := (ncard_pos (hfin x)).mp (show 0 < (B x).ncard by omega)
        exact ⟨hn,by rw [hcard x hn,hx]; omega⟩
    refine ⟨iff_test ((show Test S (fun x ↦ (B x).Nonempty) from nonempty_base_def hm hd).conj
      (show Test S (fun x ↦ (R x).ncard = N) from hlev)) heq,Fin.cons g f,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hg
      | succ i => exact hf i
    · intro x hx
      obtain ⟨hn,hr⟩ := (heq x).mpr hx
      obtain ⟨hs,he⟩ := horder x hr
      have hc : (fun i ↦ (Fin.cons g f : Fin (N + 1) → Point m → ℝ) i x) =
          Fin.cons (g x) (fun i ↦ f i x) := by
        funext i
        cases i using Fin.cases <;> rfl
      rw [hc,Fin.strictMono_cons,Fin.range_cons,he]
      have hgB := (hleast x).1 hn
      refine ⟨⟨?_,hs⟩,?_⟩
      · intro i
        have hi : f i x ∈ R x := by
          change f i x ∈ B x \ {g x}
          rw [← he]
          exact mem_range_self i
        exact lt_of_le_of_ne (hgB.2 hi.1) (Ne.symm hi.2)
      · ext t
        change (t = g x ∨ t ∈ B x ∧ t ≠ g x) ↔ t ∈ B x
        constructor
        · exact fun h ↦ h.elim (fun he ↦ he.symm ▸ hgB.1) And.left
        · intro ht
          by_cases h : t = g x
          · exact Or.inl h
          · exact Or.inr ⟨ht,h⟩

#print axioms nonempty_base_def
#print axioms cardinality_sections

end DefinableGradient.ScalarCounts
