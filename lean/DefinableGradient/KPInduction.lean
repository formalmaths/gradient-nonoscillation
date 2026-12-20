module

public import DefinableGradient.KPExact
public import DefinableGradient.CoverFinite
public import DefinableGradient.CoverSectionRotation
public import DefinableGradient.Frontier

/-! # Completing the lower-dimensional remainder in the KP decomposition -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.KP
open Cover

/-- Lemma 2.37 (pre:cover), external decomposition. The absence of immersed
patches of maximal possible dimension lowers the bound by a full unit.
Every projection with interior would supply such a patch by definable choice. -/
theorem drop_of_no_patch {m n : ℕ} {S : OMinimal} {E A : Set (Point n)}
    (hd : S.DefSet A) (hs : A ⊆ E) (he : dimension E ≤ ((m + 1 : ℕ) : EReal))
    (hp : ¬ Patch A (m + 1)) : dimension A ≤ (m : EReal) := by
  apply sSup_le
  rintro _ ⟨k,i,rfl,hi⟩
  have hk : (k : EReal) ≤ dimension E :=
    le_sSup ⟨k,i,rfl,hi.mono (interior_mono (image_mono hs))⟩
  have hk' : k ≤ m + 1 := by exact_mod_cast hk.trans he
  have hlt : k < m + 1 := hk'.lt_of_ne fun h ↦ by
    subst k
    exact hp (projected_patch hd i hi)
  exact_mod_cast Nat.le_of_lt_succ hlt

#print axioms drop_of_no_patch

/-- Lemma 2.37 (pre:cover), external decomposition. Iterate the removal of
finitely many L-regular pieces until the remaining definable set is finite.
The union of the pieces equals the given set, including when it is empty. -/
theorem induction_exact
    (step : ∀ {n m : ℕ} {S : OMinimal} {E : Set (Point n)},
      0 < m → m < n → S.DefSet E → dimension E ≤ (m : EReal) →
        ∃ T : Set (Set (Point n)), T.Finite ∧
          (∀ W ∈ T, W ⊆ E ∧ Piece S W) ∧ ¬ Patch (E \ ⋃₀ T) m)
    {n : ℕ} {S : OMinimal} {E : Set (Point n)}
    (hd : S.DefSet E) (hi : interior E = ∅) : Exact S E := by
  have aux (m : ℕ) (hm : m < n) (A : Set (Point n))
      (ha : S.DefSet A) (hb : dimension A ≤ (m : EReal)) : Exact S A := by
    induction m generalizing A with
    | zero =>
      exact exact_finite (dimension_zero_finite ha (by simpa using hb))
    | succ m ih =>
      obtain ⟨T,ht,hw,hp⟩ := step (Nat.succ_pos _) hm ha hb
      have hs : ⋃₀ T ⊆ A := sUnion_subset fun W hW ↦ (hw W hW).1
      have hD := S.difference ha (union_def ht fun W hW ↦ (hw W hW).2.1)
      have hdim := drop_of_no_patch hD sdiff_subset hb hp
      obtain ⟨P,hP,hp',he⟩ := ih (Nat.lt_of_succ_lt hm) _ hD hdim
      refine ⟨T ∪ P,ht.union hP,fun W hW ↦ hW.elim (fun h ↦ (hw W h).2) (hp' W),?_⟩
      rw [sUnion_union,he,union_sdiff_cancel hs]
  cases n with
  | zero => exact exact_finite (toFinite E)
  | succ n =>
    refine aux n (Nat.lt_succ_self _) E hd ?_
    apply sSup_le
    rintro _ ⟨k,i,rfl,h⟩
    have hk : (k : EReal) ≤ dimension E := le_sSup ⟨k,i,rfl,h⟩
    have hk' : k < n + 1 := by exact_mod_cast hk.trans_lt (Boundary.small_of_interior E hi)
    exact_mod_cast Nat.le_of_lt_succ hk'

#check @induction_exact
#print axioms induction_exact

end DefinableGradient.KP
