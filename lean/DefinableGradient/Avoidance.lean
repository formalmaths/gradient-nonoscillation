module

public import DefinableGradient.DistanceTests
public import Mathlib.Topology.Connected.Basic

/-!
# Avoidance of walls

The topological part of Lemma 2.30. Frontier.lean supplies the dimension input.
-/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient
open Time
variable {m : ℕ} {S : OMinimal} {J : Set ℝ} {𝓕 : Set (Set ℝ)} {b : ℝ → Point m}

/-- Lemma 2.30 (lem:complete), definability of the closure. -/
theorem OMinimal.closure_def {E : Set (Point m)} (h : S.DefSet E) :
    S.DefSet (closure E) := by
  rw [closure_eq_compl_interior_compl]
  exact S.complement (S.interior_def (S.complement h))

/-- Lemma 2.30 (lem:complete), definability of the frontier. -/
theorem OMinimal.frontier_def {E : Set (Point m)} (h : S.DefSet E) :
    S.DefSet (frontier E) :=
  S.difference (OMinimal.closure_def h) (S.interior_def h)

/-- External dimension facts used in Lemma 2.30 (lem:complete). -/
def FrontierDimensionStatement : Prop :=
  ∀ (T : OMinimal) (n : ℕ) (E : Set (Point n)), T.DefSet E →
    dimension (frontier E) < (n : EReal) ∧ dimension (closure E) = dimension E

/-- Lemma 2.30 (lem:complete). The ordered pair of visits in eq:wall-visits. -/
def WallVisits (J : Set ℝ) (𝓕 : Set (Set ℝ)) : Prop :=
  ∀ D ∈ 𝓕, ∀ G ⊆ J, G ∉ 𝓕 → J \ G ∉ 𝓕 →
    ∃ s ∈ D, ∃ t ∈ D, s < t ∧ Icc s t ⊆ D ∧ s ∈ G ∧ t ∈ J \ G

/-- Lemma 2.30 (lem:complete). The unconditional target. -/
def AvoidanceStatement : Prop :=
  ∀ (T : OMinimal) (n : ℕ) (I : Set ℝ) (F : Set (Set ℝ)) (u : ℝ → Point n),
    IsTimeFilter I F → ContinuousOn u I → WallVisits I F →
    (∀ H, IsWall T H → I \ u ⁻¹' H ∈ F) → CompleteOpenType T I F I u

/-- Lemma 2.30 (lem:complete), including the case of the empty closed set. -/
theorem avoid_closed (hf : IsTimeFilter J 𝓕)
    (ha : ∀ H, IsWall S H → J \ b ⁻¹' H ∈ 𝓕)
    {H : Set (Point m)} (hc : IsClosed H) (hd : S.DefSet H)
    (hlt : dimension H < (m : EReal)) : J \ b ⁻¹' H ∈ 𝓕 := by
  rcases H.eq_empty_or_nonempty with rfl | h
  · simpa using hf.self_mem
  · exact ha H ⟨h, hc, hd, hlt⟩

/-- Lemma 2.30 (lem:complete). Connected blocks avoiding the frontier have constant
indicator. This is the implication from the quoted dimension input. -/
theorem avoidance_of_dimension : FrontierDimensionStatement → AvoidanceStatement := by
  intro hdim T n I F u hf hc hv ha E hd
  obtain ⟨hfr, hcl⟩ := hdim T n E hd
  have hD := avoid_closed hf ha isClosed_frontier (OMinimal.frontier_def hd) hfr
  constructor
  · by_contra! h
    obtain ⟨s, _, t, _, hst, hsub, hs, ht⟩ :=
      hv _ hD _ inter_subset_left h.1 h.2
    have hcon := isPreconnected_Icc.image u (hc.mono (hsub.trans (hf.domain hD)))
    have hcov : u '' Icc s t ⊆ interior E ∪ interior Eᶜ := by
      rw [← compl_frontier_eq_union_interior]
      exact image_subset_iff.mpr fun _ hr ↦ (hsub hr).2
    have hdis : Disjoint (interior E) (interior Eᶜ) :=
      disjoint_compl_right.mono interior_subset interior_subset
    rcases hcon.subset_or_subset isOpen_interior isOpen_interior hdis hcov with h | h
    · exact ht.2 ⟨ht.1, (show u t ∈ E from
        interior_subset (h (mem_image_of_mem u (right_mem_Icc.mpr hst.le))))⟩
    · exact (interior_subset (h (mem_image_of_mem u (left_mem_Icc.mpr hst.le)))) hs.2
  · intro hlt
    have ha' := avoid_closed hf ha isClosed_closure (OMinimal.closure_def hd) (hcl.trans_lt hlt)
    exact hf.upward ha' (fun _ hx ↦ ⟨hx.1, fun hy ↦ hx.2 (subset_closure hy.2)⟩)
      sdiff_subset

#print axioms OMinimal.closure_def
#print axioms OMinimal.frontier_def
#print axioms avoid_closed
#print axioms avoidance_of_dimension
end DefinableGradient
