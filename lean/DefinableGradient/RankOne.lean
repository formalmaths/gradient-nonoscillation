module

public import DefinableGradient.Reference
public import DefinableGradient.Recurrence
public import DefinableGradient.Direction

/-!
# Rank one

The minimal graph theorem is stated as a proposition. Its use in the proof of
the base case is expressed by a separate implication.
-/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient
open Time Blocks

/-- Setting 2.34 (set:failure), maximality among filters retaining alternation. -/
structure Failure (S : OMinimal) (d : ℕ+) (J : Set ℝ) (x : ℝ → Point d)
    (Ω : Set (Point d)) (𝓕 : Set (Set ℝ)) (m : ℕ) (k : ℕ+)
    (A : Set (Point d)) (𝓓 : Set (Set ℝ)) : Prop where
  reference : Reference S d J x Ω 𝓕 m k
  target : S.DefSet A
  larger : 𝓕 ⊆ 𝓓
  maximal : MaximalTimeFilter (d := d) J 𝓓 x A

/-- Lemma 2.44 (lem:minimal-graph), coordinate concatenation without a cast
between equal dimensions. -/
def SplitCoords {d l q : ℕ} (u : Point d) (v : Point l) (w : Point q) : Prop :=
  d = l + q ∧ ∀ (i : Fin d) (j : Fin (l + q)), i.val = j.val → u i = concatenate v w j

/-- Lemma 2.44 (lem:minimal-graph). Linear isometric equivalences represent O(d).
Writing l + 2 ≤ d avoids truncated subtraction in the upper bound on l. -/
def MinimalGraphStatement : Prop :=
  ∀ (S : OMinimal) (d : ℕ+) (J : Set ℝ) (x : ℝ → Point d)
    (Ω : Set (Point d)) (𝓕 : Set (Set ℝ)) (m : ℕ) (k : ℕ+)
    (A : Set (Point d)) (𝓓 : Set (Set ℝ)), Failure S d J x Ω 𝓕 m k A 𝓓 →
  ∃ l : ℕ, l ≤ d.val ∧ ∃ (R : Point d ≃ₗᵢ[ℝ] Point d)
    (h : Point l → Point (d.val - l)) (b : ℝ → Point l) (w : ℝ → Point (d.val - l)),
    S.DefMap univ h ∧ (∃ C, LipschitzWith C h) ∧ ContinuousOn b J ∧ ContinuousOn w J ∧
    m ≤ l ∧ l + 2 ≤ d.val ∧ h 0 = 0 ∧
    (∀ t ∈ J, SplitCoords (R (x t)) (b t) (h (b t) + w t)) ∧
    CompleteOpenType S J 𝓓 J b ∧ Clearance S 𝓓 J b (fun t ↦ ‖w t‖) ∧
    {t ∈ J | w t = 0} ∉ 𝓓 ∧ NoLimitingDirection 𝓓 J w

/-- Corollary 2.48 (cor:start), the two classes of filters and Lemma 2.27. -/
theorem maximal_alternation {d : ℕ+} {J : Set ℝ} {x : ℝ → Point d}
    {A : Set (Point d)} {𝓕 : Set (Set ℝ)} (hf : IsTimeFilter J 𝓕)
    (ha : UnboundedAlternation J 𝓕 x A) :
    ∃ 𝓓, 𝓕 ⊆ 𝓓 ∧ MaximalTimeFilter (d := d) J 𝓓 x A := by
  let 𝔗 := {𝓖 | IsTimeFilter J 𝓖}
  let 𝔄 := {𝓖 ∈ 𝔗 | ∀ D ∈ 𝓖, ∀ r : ℕ, 0 < r →
    ∃ s ∈ J, ∃ t ∈ J, s ≤ t ∧ Icc s t ⊆ D ∧ (chains x A (Icc s t) r).Nonempty}
  have mem (𝓖) : 𝓖 ∈ 𝔄 ↔ IsTimeFilter J 𝓖 ∧ UnboundedAlternation J 𝓖 x A := by
    constructor
    · rintro ⟨hg, hu⟩
      refine ⟨hg, fun D hD r hr ↦ ?_⟩
      obtain ⟨s, hs, t, ht, hst, hi, hc⟩ := hu D hD r hr
      exact ⟨_, ⟨s, hs, t, ht, hst, rfl⟩, hi, hc⟩
    · rintro ⟨hg, hu⟩
      refine ⟨hg, fun D hD r hr ↦ ?_⟩
      obtain ⟨I, ⟨s, hs, t, ht, hst, rfl⟩, hi, hc⟩ := hu D hD r hr
      exact ⟨s, hs, t, ht, hst, hi, hc⟩
  obtain ⟨𝓓, hd, hsub, hmax⟩ :=
    maximal_extension (d := d) hf ha 𝔗 𝔄 rfl (fun _ h ↦ h.1) rfl
  obtain ⟨ht, hu⟩ := (mem 𝓓).mp hd
  exact ⟨𝓓, hsub, ht, hu, fun 𝓖 hs hg hv ↦ hmax 𝓖 ((mem 𝓖).mpr ⟨hg, hv⟩) hs⟩

/-- Corollary 2.48 (cor:start), the prefix argument for the uniform bound. -/
theorem bounded_of_not_unbounded {d : ℕ} {J : Set ℝ} {x : ℝ → Point d}
    {A : Set (Point d)} {𝓕 : Set (Set ℝ)} (hn : ¬UnboundedAlternation J 𝓕 x A) :
    BoundedChains J x 𝓕 A := by
  unfold UnboundedAlternation at hn
  push Not at hn
  obtain ⟨D, hD, r, hr, he⟩ := hn
  refine ⟨D, hD, ⟨r, hr⟩, ?_⟩
  rintro s I hb hi ⟨t, ht⟩
  change s.val ≤ r
  by_contra! hgt
  have hx : (chains x A I r).Nonempty := ⟨_, chain_prefix ht hgt.le⟩
  exact hx.ne_empty (he I hb hi)

/-- Corollary 2.48 (cor:start), original argument conditional on Lemma 2.44. -/
theorem start_of_minimal_graph : MinimalGraphStatement → StartStatement := by
  intro hmin S d J x Ω 𝓕 m k href hk A hA
  apply bounded_of_not_unbounded
  intro ha
  obtain ⟨E, γ, Q, ξ, he⟩ := href.2.2
  obtain ⟨𝓓, hs, hd⟩ := maximal_alternation (d := d) he.time ha
  obtain ⟨l, _, _, _, _, _, _, _, _, _, hlo, hhi, _⟩ :=
    hmin S d J x Ω 𝓕 m k A 𝓓 ⟨href, hA, hs, hd⟩
  have hd' : d.val = m + 1 := by simpa [hk] using href.2.1
  omega

#print axioms maximal_alternation
#print axioms bounded_of_not_unbounded
#print axioms start_of_minimal_graph
end DefinableGradient
