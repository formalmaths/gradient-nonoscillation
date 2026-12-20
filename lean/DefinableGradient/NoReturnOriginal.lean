module

public import DefinableGradient.NoReturnOutside
public import DefinableGradient.NoReturnCollar

/-! # No completed excursion in a small collar -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Barrier
open NormalChart OMinimal Formula Minimum
namespace NoReturn

/-- Lemma 2.59 (nri:s2:noreturn), retention of the union by the time filter.
The complete type excludes the lower dimensional complement in U. -/
theorem retained (C : Normal) {W} (_hw : W ⊆ C.U) (hd : C.S.DefSet W)
    (hs : dimension (C.U \ W) < (C.m : EReal)) : C.𝓙 ∩ C.B ⁻¹' W ∈ C.𝓓 := by
  have h := (C.complete _ (C.S.difference C.base.2 hd)).2 hs
  have he : C.𝓙 ∩ C.B ⁻¹' W =
      C.𝓙 ∩ (C.J \ (C.𝓙 ∩ C.B ⁻¹' (C.U \ W))) := by
    ext t
    constructor
    · rintro ⟨ht,hb⟩
      exact ⟨ht,C.time.domain C.visits.1 ht,fun h' ↦ h'.2.2 hb⟩
    rintro ⟨ht,_,hn⟩
    have hb : C.B t ∈ C.U := (C.tube.1 (C.coords t ht).1).1
    exact ⟨ht,by
      by_contra h'
      exact hn ⟨ht,hb,h'⟩⟩
  rw [he]
  exact C.time.inter C.visits.1 h

/-- Lemma 2.59 (nri:s2:noreturn), gluing κ on A to 1 on Z, including
the zero-dimensional base. -/
theorem paste {S : OMinimal} {m : ℕ} {Z A : Set (Point m)} (hz : IsOpen Z)
    (hd : S.DefSet Z) (ha : IsOpen A) (hj : Disjoint Z A) {κ}
    (hk : Positive S A κ) :
    ∃ σ, Positive S (Z ∪ A) σ ∧ EqOn σ κ A ∧ EqOn σ (fun _ ↦ 1) Z := by
  classical
  let σ (b : Point m) := if b ∈ A then κ b else (1 : ℝ)
  have h₁ : EqOn σ κ A := fun _ h ↦ ite_eq_left h
  have h₂ : EqOn σ (fun _ ↦ 1) Z :=
    fun _ h ↦ ite_eq_right (fun h' ↦ Set.disjoint_left.mp hj h h')
  refine ⟨σ,⟨?_,(continuousOn_const.congr h₂).union_of_isOpen
    (hk.2.1.congr h₁) hz ha,?_⟩,h₁,h₂⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact RankAux.point_def _ _ _
    have h := (((first m 1).mem (Nat.succ_pos _) hm hd).conj
      ((second m 1 0).eq (Formula.const 1) S)).disj
        (ScalarCounts.value_test (Nat.succ_pos _) hk.1 (first m 1) (second m 1 0))
    apply scalar_of_test
    apply iff_test h
    intro z
    constructor
    · rintro (⟨hb,he⟩|⟨hb,he⟩)
      · exact ⟨Or.inl hb,he.trans (h₂ hb).symm⟩
      · exact ⟨Or.inr hb,he.trans (h₁ hb).symm⟩
    · rintro ⟨hb|hb,he⟩
      · exact Or.inl ⟨hb,he.trans (h₂ hb)⟩
      · exact Or.inr ⟨hb,he.trans (h₁ hb)⟩
  · rintro b (hb|hb)
    · exact zero_lt_one.trans_eq (h₂ hb).symm
    · exact (hk.2.2 b hb).trans_eq (h₁ hb).symm

#print axioms retained
#print axioms paste
end NoReturn

open NoReturn

/-- Lemma 2.59 (nri:s2:noreturn), no completed excursion in a small collar. -/
theorem no_return_original : NoReturnStatement := by
  intro C
  obtain ⟨A,ha,ho,hd,hsmall,κ,hk,hbar⟩ := inner_collar C
  obtain ⟨hw,hwo,hwd,hl,hu⟩ := outside_data C ha ho hd hsmall
  have hj : Disjoint (outside C) A :=
    Set.disjoint_left.mpr (fun _ hz hb ↦ (interior_subset hz).2 (ha hb))
  have hz : C.S.DefSet (outside C) :=
    C.S.interior_def (C.S.difference C.base.2 (domain C).2.1)
  obtain ⟨σ,hσ,hσA,_⟩ := paste isOpen_interior hz ho hj hk
  refine ⟨_,hw,hwo,hwd,σ,hσ,retained C hw hwd (hl.trans_lt hu),?_⟩
  intro I hi hc hv hwidth
  have hm : C.B '' I ⊆ outside C ∪ A := image_subset_iff.mpr (fun _ ht ↦ (hi ht).2)
  have hb : ContinuousOn C.B I :=
    (visits_data C).2.fst.continuousOn.mono (hi.trans inter_subset_left)
  have hp := hv.isPreconnected.image C.B hb
  rcases hp.subset_or_subset isOpen_interior ho hj hm with he | he
  · exact outside_convex C I (fun _ ht ↦ ⟨(hi ht).1,he (mem_image_of_mem _ ht)⟩) hc hv
  · refine hbar I (fun _ ht ↦ ⟨(hi ht).1,he (mem_image_of_mem _ ht)⟩) hc hv ?_
    exact fun t ht ↦ (hwidth t ht).trans_eq (hσA (he (mem_image_of_mem _ ht)))

#print axioms no_return_original
end DefinableGradient.Barrier
