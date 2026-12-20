module

public import DefinableGradient.ScalarSectionOrder
public import DefinableGradient.AmbientMetric

/-! # Ordered smooth frontier sections over a filter member -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.ScalarCounts
open Formula OMinimal Minimum Generic Time Cover

variable {S : OMinimal} {m : ℕ} {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m}
  {A : Set (Point (m + 1))}

/-- Lemma 2.39 (lem:scalar-crossing), selecting the open part of a
finite definable cardinality partition by complete open type. -/
theorem late_cardinality {B : Point m → Set ℝ} (hm : 0 < m)
    (ht : IsTimeFilter J 𝓓) (hb : CompleteOpenType S J 𝓓 J b)
    (hd : ScalarFamily S B) (hfin : ∀ x, (B x).Finite) :
    ∃ (U : Set (Point m)) (k : ℕ), IsOpen U ∧ S.DefSet U ∧ J ∩ b ⁻¹' U ∈ 𝓓 ∧
      ∀ x ∈ U, (B x).ncard = k := by
  obtain ⟨W,N,hW,hN⟩ := generic_uniform hm hd hfin
  have hall : S.DefSet (univ : Set (Point m)) := Test.true_test S m
  have hlate : J ∩ b ⁻¹' W ∈ 𝓓 := by
    apply late_remove ht hb hall hW.defSet (by simpa using ht.self_mem)
    rw [Set.sdiff_eq,univ_inter,interior_compl]
    exact eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx (hW.dense (mem_univ _))
  let count := fun x : Point m ↦ (⟨min (B x).ncard N,
    Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (N + 1))
  have htest (i : Fin (N + 1)) : S.DefSet {x ∈ W | count x = i} := by
    apply iff_test ((show Test S (fun x ↦ x ∈ W) from hW.defSet).conj
      (show Test S (fun x ↦ (B x).ncard = i.val) from (cardinality_sections hm hd hfin i.val).1))
    intro x
    apply and_congr_right
    intro hx
    simp only [Fin.ext_iff, count, min_eq_left (hN x hx)]
  obtain ⟨i,hi⟩ := fixed_color ht hb hlate htest
  let D := {x ∈ W | count x = i}
  have hD : S.DefSet D := htest i
  refine ⟨interior D,i.val,isOpen_interior,S.interior_def hD,?_,?_⟩
  · apply late_remove ht hb hD (S.interior_def hD) hi
    exact eq_empty_iff_forall_notMem.mpr fun _ h ↦
      (interior_subset h).2 (interior_mono sdiff_subset h)
  · intro x hx
    have hxD : x ∈ D := interior_subset hx
    simpa only [count,min_eq_left (hN x hxD.1)] using congrArg Fin.val hxD.2

/-- Lemma 2.39 (lem:scalar-crossing), ordered boundary graphs of the
cylindrical decomposition above a late base. Inserting zero enforces
compatibility with the zero section and guarantees a positive list size. -/
theorem ordered_sections (hm : 0 < m) (ht : IsTimeFilter J 𝓓)
    (hb : CompleteOpenType S J 𝓓 J b) (hA : S.DefSet A) :
    ∃ (U : Set (Point m)) (p : ℕ+) (h : Fin p → Point m → ℝ),
      IsOpen U ∧ S.DefSet U ∧ J ∩ b ⁻¹' U ∈ 𝓓 ∧ (∀ i, S.DefScalar univ (h i)) ∧
      (∀ i, ContDiffOn ℝ 1 (h i) U) ∧ ∀ x ∈ U, StrictMono (fun i ↦ h i x) ∧
        range (fun i ↦ h i x) =
          insert 0 (frontier {t : ℝ | concatenate x (singletonCoord t) ∈ A}) := by
  let F (x : Point m) := {t : ℝ | concatenate x (singletonCoord t) ∈ A}
  have hF : ScalarFamily S F :=
    ((first m 1).cat (coord (Fin.last m)).single).mem (Nat.succ_pos _) (Nat.succ_pos _) hA
  let B := fun x ↦ insert 0 (frontier (F x))
  have hd : ScalarFamily S B :=
    ((coord (Fin.last m)).eq (Formula.const 0) S).disj
      (show Test S (fun z : Point (m + 1) ↦ z (Fin.last m) ∈ frontier (F (fstCoord m 1 z)))
        from hF.fiber_frontier)
  have hfin (x) : (B x).Finite := (hF.fiber_frontier_finite x).insert 0
  obtain ⟨D,k,hop,hD,hl,hk⟩ := late_cardinality hm ht hb hd hfin
  obtain ⟨t,htJ,htD⟩ := ne_empty_iff_nonempty.mp
    (show J ∩ b ⁻¹' D ≠ ∅ from fun e ↦ ht.proper (e ▸ hl))
  have hk' : 0 < k := (hk _ htD) ▸ (ncard_pos (hfin (b t))).mpr (insert_nonempty _ _)
  obtain ⟨_,f,hf,hs⟩ := cardinality_sections hm hd hfin k
  obtain ⟨V,hV,hr⟩ := good_finite hop hD (P := fun i U ↦ ContDiffOn ℝ 1 (f i) U)
    (fun i ↦ scalar_smooth hm hop hD (S.defMap_subset hm one_pos (hf i) hD (subset_univ _)) 1)
    (fun _ _ _ h hg ↦ hg.mono h)
  refine ⟨V,⟨k,hk'⟩,f,hV.op,hV.defSet,?_,hf,hr,fun x hx ↦ hs x (hk x (hV.sub hx))⟩
  apply late_remove ht hb hD hV.defSet hl
  rw [Set.sdiff_eq,interior_inter,interior_compl]
  exact eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.2 (hV.dense (interior_subset h.1))

#print axioms late_cardinality
#print axioms ordered_sections

end DefinableGradient.ScalarCounts
