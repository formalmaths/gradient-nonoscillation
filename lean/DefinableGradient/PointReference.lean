module

public import DefinableGradient.Reference
public import DefinableGradient.DefinableProjection

/-!
# Reduction of the point reference to the block assertion

The last theorem takes the general block assertion proved in `BlockOriginal` as input.
-/

@[expose] public section
open Set
noncomputable section
namespace DefinableGradient
open Time Blocks

/-- Corollary 2.25 (cor:point-block), the tail filter in eq:tail-filter. -/
def tails (J : Set ℝ) : Set (Set ℝ) :=
  {D | D ⊆ J ∧ ∃ s ∈ J, J ∩ Ioi s ⊆ D}

/-- Corollary 2.25 (cor:point-block). -/
theorem tails_time {J : Set ℝ} (hne : J.Nonempty) (ho : IsOpen J)
    (hc : J.OrdConnected) : IsTimeFilter J (tails J) := by
  refine ⟨hne, ho, hc, fun h ↦ h.1, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, s, hs, hs'⟩
    obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hs)
    obtain ⟨t, hst, htr⟩ := exists_between hlr.2
    exact hs' (show t ∈ J ∩ Ioi s from ⟨hsub ⟨hlr.1.trans hst, htr⟩, hst⟩)
  · exact fun s hs ↦ ⟨fun _ h ↦ h.1, s, hs, Subset.rfl⟩
  · rintro D E ⟨hD, s, hs, hds⟩ ⟨_, u, hu, heu⟩
    refine ⟨inter_subset_left.trans hD, max s u, ?_, ?_⟩
    · rcases max_choice s u with e | e
      · rwa [e]
      · rwa [e]
    · intro t ht
      obtain ⟨hst, hut⟩ := max_lt_iff.mp ht.2
      exact ⟨hds ⟨ht.1, hst⟩, heu ⟨ht.1, hut⟩⟩
  · rintro D E ⟨_, s, hs, hds⟩ hsub he
    exact ⟨he, s, hs, hds.trans hsub⟩

/-- Corollary 2.25 (cor:point-block), definability of the graph at the origin
by the polynomial inverse-image condition in Definition 1.4(i). -/
theorem OMinimal.defSet_origin (S : OMinimal) (n : ℕ) :
    S.DefSet ({0} : Set (Point n)) := by
  by_cases hn : 0 < n
  · let p : MvPolynomial (Fin n) ℝ := ∑ i : Fin n, MvPolynomial.X i ^ 2
    have he : {x : Point n | MvPolynomial.eval x.ofLp p ∈ ({0} : Set ℝ)} =
        ({0} : Set (Point n)) := by
      ext x
      have heval : MvPolynomial.eval x.ofLp p = ‖x‖ ^ 2 := by
        simp [p, EuclideanSpace.norm_sq_eq, map_sum]
      simp [heval]
    rw [← he, S.defSet_pos hn]
    exact S.polynomial hn p _ (convex_singleton 0)
  · obtain rfl : n = 0 := by omega
    exact S.all_zero _

/-- Corollary 2.25 (cor:point-block), construction of the rank-d reference. -/
theorem reference_at_point {S : OMinimal} {d : ℕ+} {J : Set ℝ}
    {x : ℝ → Point d} {Ω : Set (Point d)} (h : LocalTrajectory S d J x Ω) :
    Reference S d J x Ω (tails J) 0 d := by
  refine ⟨h, by simp, univ, fun _ ↦ 0, fun _ ↦ 0, fun t ↦ ‖x t‖, ?_⟩
  obtain ⟨L, ε, β, M, F, X, flow⟩ := h
  obtain ⟨hne, ho, hc⟩ := flow.interval
  have htime := tails_time hne ho hc
  refine ⟨htime, S.all_zero _, ?_, ?_, ?_, ?_, fun _ _ ↦ mem_univ _, ?_,
    fun _ _ ↦ norm_nonneg _, ?_, ?_, ?_⟩
  · exact (Bornology.isBounded_singleton (x := (0 : Point d))).subset
      (by rintro _ ⟨_, _, rfl⟩; exact mem_singleton _)
  · exact fun _ _ _ _ _ ↦ Subsingleton.elim _ _
  · unfold OMinimal.DefMap
    have he : (fun x : Point 0 ↦ concatenate x (0 : Point d)) '' univ = {0} := by
      have hz (x : Point 0) : concatenate x (0 : Point d) = 0 := by
        ext i
        refine Fin.addCases (motive := fun j ↦ concatenate x (0 : Point d) j = 0)
          (fun j ↦ Fin.elim0 j) (fun j ↦ ?_) i
        exact Fin.append_right x.ofLp (0 : Point d).ofLp j
      exact Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨0, mem_univ _, hz 0⟩, by rintro _ ⟨y, _, rfl⟩; exact hz y⟩
    rw [he]
    exact S.defSet_origin _
  · refine ⟨0, le_rfl, fun a _ b _ ↦ ?_⟩
    simp [Subsingleton.elim a b]
  · intro E _
    rcases E.eq_empty_or_nonempty with hE | hE
    · simp [hE, htime.self_mem]
    · simp [hE.eq_univ, dimension_point, htime.self_mem]
  · intro W hW
    have hdim := hW.2.2.2
    rw [hW.1.eq_univ, dimension_point] at hdim
    simp at hdim
  · intro δ hδ
    obtain ⟨s, hs, ht⟩ := flow.endpoint δ hδ
    refine ⟨fun _ ht ↦ ht.1, s, hs, fun t htu ↦ ⟨htu.1, ?_⟩⟩
    simpa using ht t htu.1 htu.2
  · simpa using htime.self_mem

/-- Corollary 2.25 (cor:point-block). Conditional reduction
only. No declaration here proves or postulates Theorem 2.22. -/
theorem block_implies_point : BlockAssertionStatement → PointReferenceStatement := by
  intro hblock S d J x Ω h A hA
  obtain ⟨D, hD, M, hM⟩ :=
    hblock S d J x Ω (tails J) 0 d (reference_at_point h) A hA
  obtain ⟨s, hs, hsub⟩ := hD.2
  obtain ⟨_, _, _, _, _, _, flow⟩ := h
  obtain ⟨hne, ho, hc⟩ := flow.interval
  refine incidence_on_tail d M J hne ho hc s hs x A ?_
  intro I hI hi
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  have hm := hM ⟨M.val + 1, Nat.succ_pos _⟩ I hI (hi.trans hsub) ⟨t, ht⟩
  exact Nat.not_succ_le_self M.val hm

#print axioms tails_time
#print axioms OMinimal.defSet_origin
#print axioms reference_at_point
#print axioms block_implies_point

end DefinableGradient
