module

public import DefinableGradient.DecayAtEndpoint
public import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic.Linarith

/-!
# Time filters and cluster values

Section 2 of *Non-oscillation of gradient trajectories for definable potentials*.
Definition 2.16 (def:filter), Time filters.
Definition 2.17 (def:late), Late events, recurrence, and limits.
Lemma 2.31 (lem:compact-filter), Cluster values on a filter.
Functions on a subset of the time axis are represented by ambient functions.
All images and inverse images used below are restricted to the given domain.
-/

@[expose] public section

noncomputable section

open Set

namespace DefinableGradient.Time

/-- Definition 2.16 (`def:filter`). The first four fields specify the ambient data. -/
structure IsTimeFilter (J : Set ℝ) (𝓕 : Set (Set ℝ)) : Prop where
  nonempty : J.Nonempty
  isOpen : IsOpen J
  ordConnected : OrdConnected J
  domain : ∀ {D}, D ∈ 𝓕 → D ⊆ J
  proper : ∅ ∉ 𝓕
  tail : ∀ s ∈ J, {t ∈ J | s < t} ∈ 𝓕
  inter : ∀ {D E}, D ∈ 𝓕 → E ∈ 𝓕 → D ∩ E ∈ 𝓕
  upward : ∀ {D E}, D ∈ 𝓕 → D ⊆ E → E ⊆ J → E ∈ 𝓕

variable {J G : Set ℝ} {𝓕 : Set (Set ℝ)}

/-- Definition 2.17(i) (`def:late`). -/
def Late (𝓕 : Set (Set ℝ)) (E : Set ℝ) : Prop := E ∈ 𝓕

/-- Definition 2.17(ii) (`def:late`). Complements are taken in the interval. -/
def Recurrent (J : Set ℝ) (𝓕 : Set (Set ℝ)) (E : Set ℝ) : Prop := J \ E ∉ 𝓕

/-- Definition 2.17(iv,v) (`def:late`). Use the Euclidean norm for each target dimension. -/
def HasLimit {Y : Type*} [NormedAddCommGroup Y]
    (𝓕 : Set (Set ℝ)) (D : Set ℝ) (f : ℝ → Y) (v : Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → {t ∈ D | ‖f t - v‖ < ε} ∈ 𝓕

/-- Definition 2.17(vi) (`def:late`). The domain and positivity conditions are explicit. -/
def LittleO (𝓕 : Set (Set ℝ)) (D : Set ℝ) (f g : ℝ → ℝ) : Prop :=
  D ∈ 𝓕 ∧ {t ∈ D | 0 < g t} ∈ 𝓕 ∧
    ∀ ε : ℝ, 0 < ε → {t ∈ D | |f t| < ε * g t} ∈ 𝓕

/-- Lemma 2.29 (lem:recurrence). The whole interval belongs to the filter. -/
theorem IsTimeFilter.self_mem (h : IsTimeFilter J 𝓕) : J ∈ 𝓕 := by
  obtain ⟨s, hs⟩ := h.nonempty
  exact h.upward (h.tail s hs) (fun _ ht ↦ ht.1) Subset.rfl

/-- Lemma 2.31 (lem:compact-filter). Finite intersections inside a fixed filter member. -/
theorem IsTimeFilter.restrictFinite (h : IsTimeFilter J 𝓕) (hG : G ∈ 𝓕)
    {ι : Type*} (D : ι → Set ℝ) (hD : ∀ i, D i ∈ 𝓕) (s : Finset ι) :
    ∃ H ∈ 𝓕, H ⊆ G ∧ ∀ i ∈ s, H ⊆ D i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨G, hG, Subset.rfl, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨H, hH, hHG, hHD⟩ := ih
    refine ⟨H ∩ D a, h.inter hH (hD a), inter_subset_left.trans hHG, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact inter_subset_right
    · exact inter_subset_left.trans (hHD i hi)

#print axioms IsTimeFilter.self_mem
#print axioms IsTimeFilter.restrictFinite


#print axioms IsTimeFilter
#print axioms Late
#print axioms Recurrent
#print axioms HasLimit
#print axioms LittleO

/-- Lemma 2.31 (lem:compact-filter). The proof works unchanged for any proper
normed target, in particular for the Euclidean direct sum in Lemma 2.33. -/
theorem compact_filter_aux {Y : Type*} [NormedAddCommGroup Y] [ProperSpace Y]
    (h : IsTimeFilter J 𝓕) (hG : G ∈ 𝓕) (u : ℝ → Y) (hu : Bornology.IsBounded (u '' G))
    (K : Set Y) (hK : K = ⋂ D : 𝓕, closure (u '' (D.val ∩ G))) :
    K.Nonempty ∧ IsCompact K ∧
    (∀ V, IsOpen V → (K ∩ V).Nonempty → Recurrent J 𝓕 (G ∩ u ⁻¹' V)) ∧
    (∀ v, K = {v} → HasLimit 𝓕 G u v) := by
  classical
  let L : 𝓕 → Set Y := fun D ↦ closure (u '' (D.val ∩ G))
  let S := closure (u '' G)
  have hS : IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hu.closure⟩
  have hcl : ∀ D, IsClosed (L D) := fun _ ↦ isClosed_closure
  have hKS : K ⊆ S := by
    rw [hK]
    exact (iInter_subset L ⟨G, hG⟩).trans
      (closure_mono (image_mono inter_subset_right))
  -- Equation eq:cluster-finite. Restriction to G also handles the empty finite family.
  have hfin (s : Finset 𝓕) :
      ∃ H ∈ 𝓕, H ⊆ G ∧ u '' H ⊆ S ∩ ⋂ D ∈ s, L D := by
    obtain ⟨H, hH, hHG, hHD⟩ :=
      h.restrictFinite hG (fun D : 𝓕 ↦ D.val) (fun D ↦ D.property) s
    refine ⟨H, hH, hHG, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨subset_closure (mem_image_of_mem u (hHG ht)), mem_iInter₂.mpr ?_⟩
    exact fun D hD ↦ subset_closure (mem_image_of_mem u ⟨hHD D hD ht, hHG ht⟩)
  have hne : K.Nonempty := by
    rw [hK]
    apply Nonempty.mono inter_subset_right (s := S ∩ ⋂ D, L D)
    apply hS.inter_iInter_nonempty L hcl
    intro s
    obtain ⟨H, hH, _, hsub⟩ := hfin s
    have hn : H.Nonempty := ne_empty_iff_nonempty.mp fun he ↦ h.proper (he ▸ hH)
    exact (hn.image u).mono hsub
  have hcompact : IsCompact K := hS.of_isClosed_subset (hK ▸ isClosed_iInter hcl) hKS
  -- Apply compactness to the closed family outside each open neighborhood of K.
  have hlate (V : Set Y) (hV : IsOpen V) (hKV : K ⊆ V) : G ∩ u ⁻¹' V ∈ 𝓕 := by
    have hdis : Disjoint (S \ V) (⋂ D, L D) := by
      rw [← show K = ⋂ D, L D from hK]
      exact disjoint_left.mpr fun _ hx hk ↦ hx.2 (hKV hk)
    obtain ⟨s, hs⟩ := (hS.diff hV).elim_finite_subfamily_closed L hcl hdis
    obtain ⟨H, hH, hHG, hsub⟩ := hfin s
    refine h.upward hH ?_ (inter_subset_left.trans (h.domain hG))
    intro t ht
    refine ⟨hHG ht, ?_⟩
    have ht' := hsub (mem_image_of_mem u ht)
    by_contra hn
    exact disjoint_left.mp hs ⟨ht'.1, hn⟩ ht'.2
  refine ⟨hne, hcompact, ?_, ?_⟩
  · rintro V hV ⟨v, hv, hvV⟩ havoid
    rw [hK] at hv
    have hv' := mem_iInter.mp hv ⟨_, havoid⟩
    obtain ⟨_, hw, t, ⟨ht, htG⟩, rfl⟩ := mem_closure_iff.mp hv' V hV hvV
    exact ht.2 ⟨htG, hw⟩
  · intro v hv ε hε
    have hin : K ⊆ Metric.ball v ε := hv ▸ singleton_subset_iff.mpr (Metric.mem_ball_self hε)
    convert hlate _ Metric.isOpen_ball hin using 1
    ext t
    simp [dist_eq_norm]

/-- Lemma 2.31 (lem:compact-filter), all four conclusions in the stated dimension. -/
theorem compact_filter {q : ℕ+}
    (h : IsTimeFilter J 𝓕) (hG : G ∈ 𝓕) (u : ℝ → Point q)
    (hu : Bornology.IsBounded (u '' G))
    (K : Set (Point q)) (hK : K = ⋂ D : 𝓕, closure (u '' (D.val ∩ G))) :
    K.Nonempty ∧ IsCompact K ∧
    (∀ V, IsOpen V → (K ∩ V).Nonempty → Recurrent J 𝓕 (G ∩ u ⁻¹' V)) ∧
    (∀ v, K = {v} → HasLimit 𝓕 G u v) :=
  compact_filter_aux h hG u hu K hK

#print axioms compact_filter_aux
#print axioms compact_filter

end DefinableGradient.Time
