module

public import DefinableGradient.TimeFilters
public import DefinableGradient.Blocks
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith

/-!
# Maximal extension, hits and ordered visits

Section 2 of *Non-oscillation of gradient trajectories for definable potentials*.
Definition 2.17(iii) (def:late), Late events, recurrence, and limits.
Lemma 2.27 (lem:maximal), Maximal extension.
Setting 2.28 (set:maximal), A target and a maximal time filter.
Lemma 2.29 (lem:recurrence), Hits and ordered visits.
Lemma 2.33 (lem:block-limit), One-sided estimates on blocks.
The target and path are arbitrary. In particular the path need not be definable.
-/

@[expose] public section

noncomputable section
namespace DefinableGradient.Time

open Set Blocks

variable {d : ℕ+} {J : Set ℝ} {𝓕 : Set (Set ℝ)} {x : ℝ → Point d} {A : Set (Point d)}

/-- Definition 2.17(iii) (def:late). The ambient assumptions are that
𝓕 is a time filter on J and the members of P are subsets of J. -/
def LateBlockProperty (J : Set ℝ) (𝓕 P : Set (Set ℝ)) : Prop :=
  ∃ D ∈ 𝓕, ∀ I, IsBlock J I → I ⊆ D → I ∈ P

/-- Lemma 2.27 (lem:maximal). The class is explicitly specified by eq:filter-class. -/
theorem maximal_extension (h : IsTimeFilter J 𝓕) (hAlt : UnboundedAlternation J 𝓕 x A)
    (𝔗 𝔉 : Set (Set (Set ℝ))) (h𝔗 : 𝔗 = {𝓖 | IsTimeFilter J 𝓖}) (hsub : 𝔉 ⊆ 𝔗)
    (h𝔉 : 𝔉 = {𝓖 ∈ 𝔗 | ∀ D ∈ 𝓖, ∀ r : ℕ, 0 < r →
      ∃ s ∈ J, ∃ t ∈ J, s ≤ t ∧ Icc s t ⊆ D ∧ (chains x A (Icc s t) r).Nonempty}) :
    ∃ 𝓓 ∈ 𝔉, 𝓕 ⊆ 𝓓 ∧ ∀ 𝓖 ∈ 𝔉, 𝓓 ⊆ 𝓖 → 𝓖 = 𝓓 := by
  have hf {𝓖} (h𝓖 : 𝓖 ∈ 𝔉) : IsTimeFilter J 𝓖 := by
    have hg := hsub h𝓖
    rw [h𝔗] at hg
    exact hg
  have mem {𝓖} (hg : IsTimeFilter J 𝓖) (ha : UnboundedAlternation J 𝓖 x A) : 𝓖 ∈ 𝔉 := by
    rw [h𝔉, h𝔗]
    refine ⟨hg, ?_⟩
    intro D hD r hr
    obtain ⟨_, ⟨s, hs, t, ht, hst, rfl⟩, hI, hc⟩ := ha D hD r hr
    exact ⟨s, hs, t, ht, hst, hI, hc⟩
  let P := {𝓖 ∈ 𝔉 | 𝓕 ⊆ 𝓖}
  have hP : 𝓕 ∈ P := ⟨mem h hAlt, Subset.rfl⟩
  have upper (C : Set (Set (Set ℝ))) (hC : C ⊆ P) (hc : IsChain (· ⊆ ·) C)
      (hn : C.Nonempty) : ⋃₀ C ∈ P := by
    have both {D E} (hD : D ∈ ⋃₀ C) (hE : E ∈ ⋃₀ C) :
        ∃ 𝓖 ∈ C, D ∈ 𝓖 ∧ E ∈ 𝓖 := by
      obtain ⟨𝓖, hg, hd⟩ := mem_sUnion.mp hD
      obtain ⟨𝓚, hk, he⟩ := mem_sUnion.mp hE
      rcases hc.total hg hk with le | ge
      · exact ⟨𝓚, hk, le hd, he⟩
      · exact ⟨𝓖, hg, hd, ge he⟩
    obtain ⟨𝓚, hk⟩ := hn
    have incl : 𝓕 ⊆ ⋃₀ C := (hC hk).2.trans (subset_sUnion_of_mem hk)
    have hu : IsTimeFilter J (⋃₀ C) := by
      refine ⟨h.nonempty, h.isOpen, h.ordConnected, ?_, ?_, fun s hs ↦ incl (h.tail s hs), ?_, ?_⟩
      · rintro D ⟨𝓖, hg, hd⟩
        exact (hf (hC hg).1).domain hd
      · rintro ⟨𝓖, hg, he⟩
        exact (hf (hC hg).1).proper he
      · intro D E hD hE
        obtain ⟨𝓖, hg, hd, he⟩ := both hD hE
        exact mem_sUnion.mpr ⟨𝓖, hg, (hf (hC hg).1).inter hd he⟩
      · rintro D E ⟨𝓖, hg, hd⟩ hDE hE
        exact mem_sUnion.mpr ⟨𝓖, hg, (hf (hC hg).1).upward hd hDE hE⟩
    refine ⟨mem hu ?_, incl⟩
    rintro D ⟨𝓖, hg, hd⟩ r hr
    have hgood : 𝓖 ∈ 𝔉 := (hC hg).1
    rw [h𝔉] at hgood
    obtain ⟨s, hs, t, ht, hst, hI, hchain⟩ := hgood.2 D hd r hr
    exact ⟨Icc s t, ⟨s, hs, t, ht, hst, rfl⟩, hI, hchain⟩
  obtain ⟨𝓓, hincl, hmax⟩ := zorn_subset_nonempty P
    (fun C hC hc hn ↦ ⟨⋃₀ C, upper C hC hc hn, fun _ hg ↦ subset_sUnion_of_mem hg⟩) 𝓕 hP
  exact ⟨𝓓, hmax.prop.1, hincl, fun _ hg hle ↦
    (hmax.eq_of_subset ⟨hg, hincl.trans hle⟩ hle).symm⟩

/-- Setting 2.28 (set:maximal), with the same fixed target and path. -/
structure MaximalTimeFilter (J : Set ℝ) (𝓓 : Set (Set ℝ))
    (x : ℝ → Point d) (A : Set (Point d)) : Prop extends IsTimeFilter J 𝓓 where
  unbounded : UnboundedAlternation J 𝓓 x A
  maximal : ∀ 𝓖, 𝓓 ⊆ 𝓖 → IsTimeFilter J 𝓖 → UnboundedAlternation J 𝓖 x A → 𝓖 = 𝓓

/-- Lemma 2.29(i) (lem:recurrence), with the avoidance extension from eq:avoid-extension. -/
theorem recurrent_iff_hit (h : MaximalTimeFilter J 𝓕 x A) {E : Set ℝ} (_hE : E ⊆ J) :
    Recurrent J 𝓕 E ↔ ∃ D ∈ 𝓕, ∃ r : ℕ, 0 < r ∧
      ∀ I, IsBlock J I → I ⊆ D → (chains x A I r).Nonempty → (I ∩ E).Nonempty := by
  classical
  let H := {F : Set ℝ | F ⊆ J ∧ ∃ D ∈ 𝓕, D \ E ⊆ F}
  have incl : 𝓕 ⊆ H := fun D hd ↦ ⟨h.domain hd, D, hd, sdiff_subset⟩
  have hJ : J \ E ∈ H := ⟨sdiff_subset, J, h.self_mem, Subset.rfl⟩
  have hfilter (hne : ∅ ∉ H) : IsTimeFilter J H := by
    refine ⟨h.nonempty, h.isOpen, h.ordConnected, fun hd ↦ hd.1,
      hne, fun s hs ↦ incl (h.tail s hs), ?_, ?_⟩
    · rintro F K ⟨hF, D, hd, hdF⟩ ⟨_, G, hg, hgK⟩
      refine ⟨inter_subset_left.trans hF, D ∩ G, h.inter hd hg, ?_⟩
      exact fun _ ht ↦ ⟨hdF ⟨ht.1.1, ht.2⟩, hgK ⟨ht.1.2, ht.2⟩⟩
    · rintro F K ⟨_, D, hd, hdF⟩ hFK hK
      exact ⟨hK, D, hd, hdF.trans hFK⟩
  constructor
  · intro hrec
    by_contra! hh
    have ha : UnboundedAlternation J H x A := by
      rintro F ⟨_, D, hd, hdF⟩ r hr
      obtain ⟨I, hi, hiD, hc, hmiss⟩ := hh D hd r hr
      refine ⟨I, hi, ?_, hc⟩
      intro t ht
      exact hdF ⟨hiD ht, fun he ↦ (show (I ∩ E).Nonempty from ⟨t, ht, he⟩).ne_empty hmiss⟩
    have hne : ∅ ∉ H := by
      intro he
      obtain ⟨_, ⟨s, _, t, _, hst, rfl⟩, hi, _⟩ := ha ∅ he 1 Nat.one_pos
      exact hi (left_mem_Icc.mpr hst)
    exact hrec (h.maximal H incl (hfilter hne) ha ▸ hJ)
  · rintro ⟨D, hd, r, hr, hh⟩ havoid
    obtain ⟨I, hi, hiD, hc⟩ := h.unbounded _ (h.inter hd havoid) r hr
    obtain ⟨t, ht, he⟩ := hh I hi (hiD.trans inter_subset_left) hc
    exact (hiD ht).2.2 he

/-- Lemma 2.29(ii) (lem:recurrence) by finite intersections and De Morgan's law. -/
theorem finite_union (h : IsTimeFilter J 𝓕) (S : Set (Set ℝ)) (hs : S.Finite)
    (ha : ∀ E ∈ S, J \ E ∈ 𝓕) : J \ ⋃₀ S ∈ 𝓕 := by
  induction S, hs using Set.Finite.induction_on with
  | empty => simpa using h.self_mem
  | @insert E S _ _ ih =>
    rw [sUnion_insert, show J \ (E ∪ ⋃₀ S) = (J \ E) ∩ (J \ ⋃₀ S) by
      ext t
      simp only [mem_sdiff, mem_inter_iff, mem_union]
      tauto]
    exact h.inter (ha E (mem_insert _ _)) (ih fun _ hE ↦ ha _ (mem_insert_of_mem _ hE))

#print axioms LateBlockProperty
#print axioms maximal_extension
#print axioms MaximalTimeFilter
#print axioms recurrent_iff_hit
#print axioms finite_union


/-- Lemma 2.29(iii) (lem:recurrence). Divide a chain of length q*r into q
successive groups of length r, using the first m i entries of group i. -/
theorem ordered_visits (h : MaximalTimeFilter J 𝓕 x A) {D : Set ℝ} (hd : D ∈ 𝓕)
    {q : ℕ} (hq : 0 < q) (E : Fin q → Set ℝ) (he : ∀ i, E i ⊆ J)
    (hrc : ∀ i, Recurrent J 𝓕 (E i)) :
    ∃ I, IsBlock J I ∧ I ⊆ D ∧ ∃ s : Fin q → ℝ, (∀ i, s i ∈ I ∩ E i) ∧ StrictMono s := by
  classical
  have hitEach (i : Fin q) := (recurrent_iff_hit h (he i)).mp (hrc i)
  choose H hH m hm hhit using hitEach
  let r := Finset.univ.sup m
  have hmr (i : Fin q) : m i ≤ r := Finset.le_sup (Finset.mem_univ i)
  have hr : 0 < r := lt_of_lt_of_le (hm ⟨0, hq⟩) (hmr _)
  obtain ⟨G, hg, hgD, hgH⟩ := h.restrictFinite hd H hH Finset.univ
  obtain ⟨I, hi, hiG, t, ht, ho, ha⟩ := h.unbounded G hg (q * r) (Nat.mul_pos hq hr)
  have hconn : OrdConnected I := by
    obtain ⟨_, _, _, _, _, rfl⟩ := hi
    exact ordConnected_Icc
  have hIJ : I ⊆ J := hiG.trans (h.domain hg)
  have hend (i : Fin q) : i.val * r + r ≤ q * r := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ i.isLt
  let L (i : Fin q) : Fin (q * r) := ⟨i.val * r, by have := hend i; omega⟩
  let R (i : Fin q) : Fin (q * r) := ⟨i.val * r + r - 1, by have := hend i; omega⟩
  let j (i : Fin q) (k : Fin (m i)) : Fin (q * r) :=
    ⟨i.val * r + k.val, by have := hend i; have := hmr i; omega⟩
  have subinterval (i : Fin q) : Icc (t (L i)) (t (R i)) ⊆ I :=
    hconn.out (ht _) (ht _)
  have visits (i : Fin q) : ∃ s, s ∈ Icc (t (L i)) (t (R i)) ∩ E i := by
    have hle : L i ≤ R i := by
      change i.val * r ≤ i.val * r + r - 1
      omega
    refine hhit i _ ⟨_, hIJ (ht _), _, hIJ (ht _), ho.monotone hle, rfl⟩
      ((subinterval i).trans (hiG.trans (hgH i (Finset.mem_univ i)))) ⟨t ∘ j i, ?_, ?_, ?_⟩
    · intro k
      refine ⟨ho.monotone ?_, ho.monotone ?_⟩
      · exact Nat.le_add_right _ _
      · change i.val * r + k.val ≤ i.val * r + r - 1
        have := hmr i
        omega
    · intro a b hab
      exact ho (show j i a < j i b from Nat.add_lt_add_left hab _)
    · intro a b hab
      apply ha
      change i.val * r + a.val + 1 = i.val * r + b.val
      omega
  choose s hs using visits
  refine ⟨I, hi, hiG.trans hgD, s, fun i ↦ ⟨subinterval i (hs i).1, (hs i).2⟩, ?_⟩
  intro i k hik
  have hstep : i.val * r + r ≤ k.val * r := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hik
  have hlt : R i < L k := by
    change i.val * r + r - 1 < k.val * r
    omega
  exact lt_of_le_of_lt (hs i).1.2 (lt_of_lt_of_le (ho hlt) (hs k).1.1)

/-- Lemma 2.29 (lem:recurrence), the three assertions together. -/
theorem recurrence (h : MaximalTimeFilter J 𝓕 x A) :
    (∀ E ⊆ J, Recurrent J 𝓕 E ↔ ∃ D ∈ 𝓕, ∃ r : ℕ, 0 < r ∧
      ∀ I, IsBlock J I → I ⊆ D → (chains x A I r).Nonempty → (I ∩ E).Nonempty) ∧
    (∀ S : Set (Set ℝ), S.Finite → (∀ E ∈ S, E ⊆ J) →
      (∀ E ∈ S, J \ E ∈ 𝓕) → J \ ⋃₀ S ∈ 𝓕) ∧
    (∀ D ∈ 𝓕, ∀ q : ℕ, 0 < q → ∀ E : Fin q → Set ℝ, (∀ i, E i ⊆ J) →
      (∀ i, Recurrent J 𝓕 (E i)) →
        ∃ I, IsBlock J I ∧ I ⊆ D ∧ ∃ s : Fin q → ℝ, (∀ i, s i ∈ I ∩ E i) ∧ StrictMono s) :=
  ⟨fun _ he ↦ recurrent_iff_hit h he, fun S hs _ ↦ finite_union h.toIsTimeFilter S hs,
    fun _ hd _ hq ↦ ordered_visits h hd hq⟩

#print axioms ordered_visits
#print axioms recurrence


/-- Lemma 2.33 (lem:block-limit). The Euclidean sum of the scalar and vector is
represented by WithLp 2. The ordered-visit and cost hypotheses are given separately. -/
theorem block_limit {G : Set ℝ} {q : ℕ+} {c : ℝ}
    (h : IsTimeFilter J 𝓕) (hg : G ∈ 𝓕) (hc : 0 ≤ c)
    (W : ℝ → ℝ) (u : ℝ → Point q)
    (hw : Bornology.IsBounded (W '' G)) (hu : Bornology.IsBounded (u '' G))
    (hvisit : ∀ D ∈ 𝓕, ∀ E₁ ⊆ J, ∀ E₂ ⊆ J, Recurrent J 𝓕 E₁ → Recurrent J 𝓕 E₂ →
      ∃ s ∈ D, ∃ t ∈ D, s < t ∧ Icc s t ⊆ D ∧ s ∈ E₁ ∧ t ∈ E₂)
    (hcost : ∀ ε : ℝ, 0 < ε → ∃ D ∈ 𝓕, D ⊆ G ∧
      ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Icc s t ⊆ D →
        W t - W s ≤ ε - c * Metric.diam (u '' Icc s t)) :
    ∃ a : ℝ, ∃ v : Point q, HasLimit 𝓕 G W a ∧ HasLimit 𝓕 G (fun t ↦ c • u t) v := by
  let f : ℝ → WithLp 2 (ℝ × Point q) := fun t ↦ WithLp.toLp 2 (W t, c • u t)
  have hf : Bornology.IsBounded (f '' G) := by
    have hw' := Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hw.closure⟩
    have hu' := Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hu.closure⟩
    have hcu : Continuous (fun z : Point q ↦ c • z) := continuous_id.const_smul c
    have hf' := (hw'.prod (hu'.image hcu)).image (WithLp.prod_continuous_toLp 2 ℝ (Point q))
    apply hf'.isBounded.subset
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(W t, c • u t), ⟨subset_closure (mem_image_of_mem W ht),
      mem_image_of_mem _ (subset_closure (mem_image_of_mem u ht))⟩, rfl⟩
  let K := ⋂ D : 𝓕, closure (f '' (D.val ∩ G))
  obtain ⟨hne, _, hrec, hlim⟩ := compact_filter_aux h hg f hf K rfl
  have hbound (z) (hz : z ∈ K) (w) (hwk : w ∈ K) (ε : ℝ) (hε : 0 < ε) :
      w.fst - z.fst + dist z.snd w.snd ≤ 5 * ε := by
    obtain ⟨D, hd, hdg, hdec⟩ := hcost ε hε
    have visit (a) (ha : a ∈ K) : Recurrent J 𝓕 (G ∩ f ⁻¹' Metric.ball a ε) :=
      hrec _ Metric.isOpen_ball ⟨a, ha, Metric.mem_ball_self hε⟩
    obtain ⟨s, hs, t, ht, hst, hI, ⟨_, hs'⟩, ⟨_, ht'⟩⟩ :=
      hvisit D hd _ (inter_subset_left.trans (h.domain hg)) _
        (inter_subset_left.trans (h.domain hg)) (visit z hz) (visit w hwk)
    have hdia := Metric.dist_le_diam_of_mem (hu.subset (image_mono (hI.trans hdg)))
      (mem_image_of_mem u (left_mem_Icc.mpr hst.le))
      (mem_image_of_mem u (right_mem_Icc.mpr hst.le))
    have hordered : W t - W s + dist (c • u s) (c • u t) ≤ ε := by
      rw [dist_smul₀, Real.norm_of_nonneg hc]
      linarith only [hdec s hs t ht hst.le hI, mul_le_mul_of_nonneg_left hdia hc]
    have hsz : dist (f s) z < ε := hs'
    have htw : dist (f t) w < ε := ht'
    have hsz₁ : dist (W s) z.fst < ε := lt_of_le_of_lt (WithLp.dist_fst_le (f s) z) hsz
    have htw₁ : dist (W t) w.fst < ε := lt_of_le_of_lt (WithLp.dist_fst_le (f t) w) htw
    have hsz₂ : dist (c • u s) z.snd < ε := lt_of_le_of_lt (WithLp.dist_snd_le (f s) z) hsz
    have htw₂ : dist (c • u t) w.snd < ε := lt_of_le_of_lt (WithLp.dist_snd_le (f t) w) htw
    rw [Real.dist_eq, abs_lt] at hsz₁ htw₁
    rw [dist_comm] at hsz₂
    linarith only [hsz₁.2, htw₁.1, hsz₂, htw₂, hordered,
      dist_triangle4 z.snd (c • u s) (c • u t) w.snd]
  obtain ⟨z, hz⟩ := hne
  have hsingle : K = {z} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨hz, ?_⟩
    intro w hw'
    have hzero : |w.fst - z.fst| + dist z.snd w.snd ≤ 0 := by
      by_contra! hpos
      let ε := (|w.fst - z.fst| + dist z.snd w.snd) / 10
      have hε : 0 < ε := div_pos hpos (by norm_num)
      have h₁ := hbound z hz w hw' ε hε
      have h₂ := hbound w hw' z hz ε hε
      rw [dist_comm] at h₂
      dsimp [ε] at h₁ h₂
      rcases le_total z.fst w.fst with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h₁ hpos
        linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h₂ hpos
        linarith
    have hab : |w.fst - z.fst| ≤ 0 := by linarith [dist_nonneg (x := z.snd) (y := w.snd)]
    have hd : dist z.snd w.snd ≤ 0 := by linarith [abs_nonneg (w.fst - z.fst)]
    exact WithLp.ofLp_injective 2 (Prod.ext (sub_eq_zero.mp (abs_nonpos_iff.mp hab))
      (dist_eq_zero.mp (le_antisymm hd dist_nonneg)).symm)
  have hfz := hlim z hsingle
  refine ⟨z.fst, z.snd, ?_, ?_⟩
  · intro ε hε
    refine h.upward (hfz ε hε) ?_ (fun _ ht ↦ h.domain hg ht.1)
    intro t ht
    refine ⟨ht.1, ?_⟩
    exact lt_of_le_of_lt (WithLp.norm_fst_le ℝ (f t - z)) ht.2
  · intro ε hε
    refine h.upward (hfz ε hε) ?_ (fun _ ht ↦ h.domain hg ht.1)
    intro t ht
    refine ⟨ht.1, ?_⟩
    exact lt_of_le_of_lt (WithLp.norm_snd_le ℝ (f t - z)) ht.2

#print axioms block_limit

end DefinableGradient.Time
