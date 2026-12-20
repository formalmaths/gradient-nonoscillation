module

public import DefinableGradient.ProfileDefinitions
public import DefinableGradient.DistanceTests

/-!
# Restriction and convergence on a complete open family

Lemma 3.5 (lem:family) in the preprint. The observer is given on the ambient
space and is evaluated only on V. The uniform estimates have zero extra
fiber coordinates, as required by Definition 3.4 for functions on the base.
-/

@[expose] public section
noncomputable section
open Set WithLp
namespace DefinableGradient

variable {m q : ℕ+} {S : OMinimal} {U V : Set (Point m)} {𝓣 : Set (Set (Point m))}

/-- The full-dimensional case of the dimension criterion used in Lemma 3.5(i)
(lem:family). A projection keeping every coordinate is an invertible reordering. -/
theorem full_projection_interior {n : ℕ} (E : Set (Point n)) (i : Fin n ↪ Fin n)
    (h : (interior ((fun x : Point n ↦ (toLp 2 fun j ↦ x (i j) : Point n)) '' E)).Nonempty) :
    (interior E).Nonempty := by
  let π : Point n → Point n := fun x ↦ toLp 2 fun j ↦ x (i j)
  have hπ : Continuous π := by
    unfold π
    fun_prop
  have hinj : Function.Injective π := by
    intro x y hxy
    ext j
    obtain ⟨l, rfl⟩ := (Finite.injective_iff_surjective.mp i.injective) j
    exact congrArg (fun v : Point n ↦ v l) hxy
  obtain ⟨y, hy⟩ := h
  obtain ⟨x, hx, rfl⟩ := interior_subset hy
  have hpre : π ⁻¹' interior (π '' E) ⊆ E := by
    intro t ht
    obtain ⟨s, hs, he⟩ := interior_subset (show π t ∈ interior (π '' E) from ht)
    exact hinj he ▸ hs
  exact ⟨x, interior_maximal hpre (isOpen_interior.preimage hπ) hy⟩

/-- Lemma 3.5(i) (lem:family), the complement of the interior within a set
has dimension strictly smaller than the ambient positive dimension. -/
theorem dimension_diff_interior_lt (V : Set (Point m)) :
    dimension (V \ interior V) < (m.val : EReal) := by
  have hpos := m.property
  have hlt : ((m.val - 1 : ℕ) : EReal) < (m.val : EReal) := by
    rw [← EReal.coe_natCast, ← EReal.coe_natCast]
    exact EReal.coe_lt_coe (by exact_mod_cast (Nat.sub_lt hpos Nat.one_pos))
  refine lt_of_le_of_lt (sSup_le ?_) hlt
  rintro r ⟨k, i, rfl, hi⟩
  have hkm : k ≤ m.val := by simpa using Fintype.card_le_of_embedding i
  have hne : k ≠ m.val := by
    intro he
    subst k
    obtain ⟨x, hx⟩ := full_projection_interior _ i hi
    exact (interior_subset hx).2 (interior_mono sdiff_subset hx)
  rw [← EReal.coe_natCast, ← EReal.coe_natCast]
  exact EReal.coe_le_coe (by exact_mod_cast (show k ≤ m.val - 1 by omega))

namespace CompleteOpenFamily

/-- Definition 3.3 (def:base-family), finite intersection step for Lemma 3.5. -/
theorem inter_mem (h : CompleteOpenFamily S U 𝓣) {E F : Set (Point m)}
    (he : E ∈ 𝓣) (hf : F ∈ 𝓣) : E ∩ F ∈ 𝓣 := by
  have hE := h.members E he
  have hF := h.members F hf
  refine h.supersets E he F hf _ (inter_subset_left.trans hE.1) ?_ Subset.rfl
  exact (S.defSet_pos m.property _).mpr (S.boolean m.property
    ((S.defSet_pos m.property _).mp hE.2) ((S.defSet_pos m.property _).mp hF.2)).1

/-- Definition 3.3 (def:base-family). Empty sets cannot have full dimension. -/
theorem member_nonempty (h : CompleteOpenFamily S U 𝓣) (hv : V ∈ 𝓣) : V.Nonempty := by
  have hd := h.full _ hv
  by_contra he
  rw [Set.not_nonempty_iff_eq_empty.mp he, dimension_empty, ← EReal.coe_natCast] at hd
  exact (EReal.bot_lt_coe _).ne hd

/-- Lemma 3.5(i) (lem:family), by the dimension bound and the choice of a side. -/
theorem interior_mem (h : CompleteOpenFamily S U 𝓣) (hv : V ∈ 𝓣) : interior V ∈ 𝓣 := by
  have hi := S.interior_def (h.members _ hv).2
  rcases h.choice _ (interior_subset.trans (h.members _ hv).1) hi with hi | hc
  · exact hi
  have hd := h.full _ (h.inter_mem hv hc)
  have he : V ∩ (U \ interior V) = V \ interior V := by
    ext x
    exact ⟨fun hx ↦ ⟨hx.1, hx.2.2⟩, fun hx ↦ ⟨hx.1, (h.members _ hv).1 hx.1, hx.2⟩⟩
  rw [he] at hd
  exact False.elim ((dimension_diff_interior_lt V).ne hd)

/-- Lemma 3.5(ii) (lem:family). A common cluster value exists by compactness
of the closures of all restricted images and their finite intersection property. -/
theorem cluster (h : CompleteOpenFamily S U 𝓣) (hv : V ∈ 𝓣)
    (f : Point m → Point q) (hb : Bornology.IsBounded (f '' V)) :
    ∃ p, ∀ E ∈ 𝓣, p ∈ closure (f '' (E ∩ V)) := by
  let K := fun E : 𝓣 ↦ closure (f '' (E.val ∩ V))
  let inst : Nonempty 𝓣 := ⟨⟨V, hv⟩⟩
  have hdir : Directed (· ⊇ ·) K := by
    intro E F
    refine ⟨⟨E.val ∩ F.val, h.inter_mem E.property F.property⟩, ?_, ?_⟩
    · exact closure_mono (image_mono (fun _ hx ↦ ⟨hx.1.1, hx.2⟩))
    · exact closure_mono (image_mono (fun _ hx ↦ ⟨hx.1.2, hx.2⟩))
  have hne (E : 𝓣) : (K E).Nonempty :=
    ((h.member_nonempty (h.inter_mem E.property hv)).image f).closure
  have hcomp (E : 𝓣) : IsCompact (K E) :=
    (hb.subset (image_mono (show E.val ∩ V ⊆ V from inter_subset_right))).isCompact_closure
  obtain ⟨p, hp⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hdir hne
      hcomp (fun _ ↦ isClosed_closure)
  exact ⟨p, fun E he ↦ mem_iInter.mp hp ⟨E, he⟩⟩

/-- Lemma 3.5(ii) (lem:family). The definable inverse image of a ball must be
a member, since the complementary choice contradicts the cluster property. -/
theorem convergence (h : CompleteOpenFamily S U 𝓣) (hv : V ∈ 𝓣)
    (f : Point m → Point q) (hb : Bornology.IsBounded (f '' V)) (hf : S.DefMap V f) :
    ∃ p : Point q, FamilyLimit (n := 0) 𝓣 V f p := by
  obtain ⟨p, hp⟩ := h.cluster hv f hb
  refine ⟨p, ?_⟩
  intro ε hε
  let B := V ∩ f ⁻¹' Metric.ball p ε
  have hB : B ∈ 𝓣 := by
    rcases h.choice B (inter_subset_left.trans (h.members _ hv).1)
      (S.defSet_ball_preimage hf p ε hε) with hm | hc
    · exact hm
    obtain ⟨_, ⟨x, hx, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (hp _ hc) ε hε
    exact (hx.1.2 ⟨hx.2, Metric.mem_ball.mpr (by rwa [dist_comm])⟩).elim
  refine ⟨B, hB, ?_⟩
  intro x _ hx
  change x ∈ B at hx
  rw [mul_one, ← dist_eq_norm]
  exact (Metric.mem_ball.mp hx.2).le

#print axioms inter_mem
#print axioms member_nonempty
#print axioms interior_mem
#print axioms cluster
#print axioms convergence
end CompleteOpenFamily

/-- Lemma 3.5 (lem:family), both conclusions with the original hypotheses. -/
theorem family_restriction_and_convergence (S : OMinimal) (m q : ℕ+)
    (U : Set (Point m)) (𝓣 : Set (Set (Point m))) (h : CompleteOpenFamily S U 𝓣)
    (V : Set (Point m)) (hv : V ∈ 𝓣) (f : Point m → Point q)
    (hb : Bornology.IsBounded (f '' V)) (hf : S.DefMap V f) :
    interior V ∈ 𝓣 ∧ ∃ p : Point q, FamilyLimit (n := 0) 𝓣 V f p :=
  ⟨h.interior_mem hv, h.convergence hv f hb hf⟩

#print axioms family_restriction_and_convergence
#print axioms full_projection_interior
#print axioms dimension_diff_interior_lt
end DefinableGradient
