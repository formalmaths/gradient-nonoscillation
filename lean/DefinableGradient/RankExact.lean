module

public import DefinableGradient.BlockRotateRank
public import DefinableGradient.GraphWall
import Mathlib.Tactic.Linarith

/-! # The exact base dimension at the first failing rank -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient
open Blocks NormalChart Time Formula Minimum OMinimal

/-- Proposition 2.52 (nri:s2:blocks), data in eq:rank-vertical once the
base dimension has been shown to equal m by the smaller rank bounds. -/
structure ExactGraph (S : OMinimal) (m : ℕ) (k : ℕ+) (J : Set ℝ)
    (x : ℝ → Point (dim m k)) (𝓕 : Set (Set ℝ)) (A : Set (Point (dim m k))) where
  𝓓 : Set (Set ℝ)
  R : Point (dim m k) ≃ₗᵢ[ℝ] Point (dim m k)
  h : Point m → Point k
  b : ℝ → Point m
  w : ℝ → Point k
  larger : 𝓕 ⊆ 𝓓
  original : MaximalTimeFilter (d := dim m k) J 𝓓 x A
  maximal : MaximalTimeFilter (d := dim m k) J 𝓓 (R ∘ x) (R '' A)
  definable : S.DefMap univ h
  lipschitz : ∃ C, LipschitzWith C h
  continuousB : ContinuousOn b J
  continuousW : ContinuousOn w J
  zero : h 0 = 0
  vertical : ∀ t ∈ J, R (x t) = concatenate (b t) (h (b t) + w t)
  complete : CompleteOpenType S J 𝓓 J b
  clearance : Clearance S 𝓓 J b (fun t ↦ ‖w t‖)
  nonzero : {t ∈ J | w t = 0} ∉ 𝓓
  direction : NoLimitingDirection 𝓓 J w
  limitB : HasLimit 𝓓 J b 0
  limitW : HasLimit 𝓓 J w 0
  limit : HasLimit 𝓓 J (fun t ↦ concatenate (b t) (w t)) 0

#print axioms ExactGraph

namespace RankExact

variable {l q n : ℕ} {S : OMinimal} {𝓓 : Set (Set ℝ)} {J : Set ℝ}
  {h : Point l → Point q} {b : ℝ → Point l} {w : ℝ → Point q}

/-- Proposition 2.52 (nri:s2:blocks), eq:rank-vertical. The base and vertical
residual tend jointly to zero by continuity of h and the endpoint condition. -/
theorem joint_limit (ht : IsTimeFilter J 𝓓) {x : ℝ → Point n}
    (hx : ∀ δ > (0 : ℝ), ∃ s ∈ J, ∀ t ∈ J, s < t → ‖x t‖ < δ)
    (hd : n = l + q) (R : Point n ≃ₗᵢ[ℝ] Point n) (hh : Continuous h) (h0 : h 0 = 0)
    (hv : ∀ t ∈ J, SplitCoords (R (x t)) (b t) (h (b t) + w t)) :
    HasLimit 𝓓 J (fun t ↦ concatenate (b t) (w t)) 0 := by
  subst n
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := Metric.continuousAt_iff.mp (hh.continuousAt (x := 0))
    (ε / 3) (by positivity)
  obtain ⟨s, hsJ, hx'⟩ := hx (min δ (ε/3)) (by positivity)
  refine ht.upward (ht.tail s hsJ) ?_ (fun _ h ↦ h.1)
  rintro t ⟨htJ, hst⟩
  have he : R (x t) = concatenate (b t) (h (b t) + w t) := PiLp.ext fun i ↦ (hv t htJ).2 i i rfl
  have hnorm := hx' t htJ hst
  rw [← R.norm_map, he] at hnorm
  have hb := (Fourth.norm_first _ _).trans_lt hnorm
  have hv' : ‖h (b t) + w t‖ ≤ ‖concatenate (b t) (h (b t) + w t)‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Fourth.norm_cat]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hsmall := hs (x := b t) (by rw [dist_zero_right]; exact (lt_min_iff.mp hb).1)
  rw [h0, dist_zero_right] at hsmall
  have hw := norm_sub_le (h (b t) + w t) (h (b t))
  rw [add_sub_cancel_left] at hw
  refine ⟨htJ, ?_⟩
  dsimp only
  rw [sub_zero]
  have hc : ‖concatenate (b t) (w t)‖ ≤ ‖b t‖ + ‖w t‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), Fourth.norm_cat, add_sq]
    linarith only [mul_nonneg (norm_nonneg (b t)) (norm_nonneg (w t))]
  linarith only [hc, hw, hsmall, (lt_min_iff.mp hb).2, hv', (lt_min_iff.mp hnorm).2]

/-- Proposition 2.52 (nri:s2:blocks). Take both coordinate projections
of the joint limit, in particular the limit of the vertical residual. -/
theorem limits (ht : IsTimeFilter J 𝓓)
    (hl : HasLimit 𝓓 J (fun t ↦ concatenate (b t) (w t)) 0) :
    HasLimit 𝓓 J b 0 ∧ HasLimit 𝓓 J w 0 := by
  have h (ε : ℝ) (he : 0 < ε) := hl ε he
  simp only [sub_zero] at h
  constructor
  · intro ε he
    simp only [sub_zero]
    exact ht.upward (h ε he) (fun t h' ↦ ⟨h'.1, (Fourth.norm_first _ _).trans_lt h'.2⟩)
      (fun _ h ↦ h.1)
  · intro ε he
    simp only [sub_zero]
    refine ht.upward (h ε he) ?_ (fun _ h ↦ h.1)
    rintro t ⟨ht', hv⟩
    refine ⟨ht', lt_of_le_of_lt ?_ hv⟩
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Fourth.norm_cat]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- Proposition 2.52 (nri:s2:blocks). The graph map on the open unit
ball has a definable graph, also when l is zero. -/
theorem graph_on_ball (hq : 0 < q) (hh : S.DefMap univ h) :
    S.DefMap (Metric.ball (0 : Point l) 1) (fun u ↦ concatenate u (h u)) := by
  let d := l + q
  let u := fstCoord l d
  let v := last l d
  have hd := Nat.add_pos_right l hq
  have hk := Nat.add_pos_right l hd
  have hb := (first l d).sq.lt (Formula.const 1) S
  have hu : Tuple (fun t ↦ fstCoord l q (v t)) := fun i ↦ second l d (i.castAdd q)
  apply map_of_test
  apply iff_test (hb.conj (((first l d).eq hu S).conj ((second l d).mem hk hd hh)))
  intro t
  change (‖u t‖ ^ 2 < 1 ∧ u t = fstCoord l q (v t) ∧
    v t ∈ (fun x ↦ concatenate x (h x)) '' univ) ↔
    u t ∈ Metric.ball 0 1 ∧ v t = concatenate (u t) (h (u t))
  rw [Metric.mem_ball, dist_zero_right, ← one_pow 2, sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow]
  constructor
  · rintro ⟨hl, he, x, _, hx⟩
    rw [← hx, fstCoord_concat] at he
    exact ⟨hl, by rw [he]; exact hx.symm⟩
  · rintro ⟨hl, he⟩
    exact ⟨hl, by rw [he, fstCoord_concat], _, mem_univ _, he.symm⟩

#print axioms joint_limit
#print axioms limits
#print axioms graph_on_ball

/-- Proposition 2.52 (nri:s2:blocks). Replacing b by zero outside the
unit ball preserves the complete type and clearance on the filter. -/
theorem replace_base (ht : IsTimeFilter J 𝓓)
    (hb : CompleteOpenType S J 𝓓 J b) (hc : Clearance S 𝓓 J b (fun t ↦ ‖w t‖))
    (hD : J ∩ b ⁻¹' Metric.ball 0 1 ∈ 𝓓) :
    let Q := fun t ↦ (Metric.ball (0 : Point l) 1).indicator id (b t)
    MapsTo Q J (Metric.ball 0 1) ∧ CompleteOpenType S J 𝓓 J Q ∧
      Clearance S 𝓓 J Q (fun t ↦ ‖w t‖) := by
  intro Q
  have he (t) (h : t ∈ J ∩ b ⁻¹' Metric.ball 0 1) : Q t = b t :=
    indicator_of_mem h.2 _
  have hout (E : Set (Point l)) (h : J \ (J ∩ b ⁻¹' E) ∈ 𝓓) :
      J \ (J ∩ Q ⁻¹' E) ∈ 𝓓 := by
    apply ht.upward (ht.inter hD h) _ sdiff_subset
    intro t ht
    refine ⟨ht.1.1, fun h ↦ ht.2.2 ⟨ht.1.1, ?_⟩⟩
    rw [mem_preimage, ← he t ht.1]
    exact h.2
  refine ⟨?_, ?_, ?_⟩
  · intro t _
    by_cases h : b t ∈ Metric.ball 0 1
    · simpa only [Q, indicator_of_mem h, id] using h
    simp [Q, h]
  · intro E hE
    obtain ⟨hd, hdim⟩ := hb E hE
    refine ⟨hd.imp ?_ (hout E), fun h ↦ hout E (hdim h)⟩
    intro h
    apply ht.upward (ht.inter hD h) _ inter_subset_left
    exact fun t ht ↦ ⟨ht.1.1, by rw [mem_preimage, he t ht.1]; exact ht.2.2⟩
  · intro W hW ε hε
    refine ht.upward (ht.inter hD (hc W hW ε hε)) ?_ (fun _ h ↦ h.1)
    exact fun t ht ↦ ⟨ht.1.1, by rw [he t ht.1]; exact ht.2.2⟩

/-- Proposition 2.52 (nri:s2:blocks), eq:rank-remainder. On the unit ball
take the inverse rotation of the full graph. Its inverse is 1-Lipschitz,
and the graph discrepancy equals the norm of the vertical residual. -/
theorem new_reference {d : ℕ+} {x : ℝ → Point d} (ht : IsTimeFilter J 𝓓)
    (hd : d.val = l + q) (hq : 0 < q) (R : Point d ≃ₗᵢ[ℝ] Point d)
    (hh : S.DefMap univ h) (hlip : ∃ K, LipschitzWith K h)
    (hv : ∀ t ∈ J, SplitCoords (R (x t)) (b t) (h (b t) + w t))
    (hb : CompleteOpenType S J 𝓓 J b) (hc : Clearance S 𝓓 J b (fun t ↦ ‖w t‖))
    (hb0 : HasLimit 𝓓 J b 0) (hw0 : HasLimit 𝓓 J w 0) :
    ∃ α Q, ReferenceData S (d := d) J x 𝓓 (Metric.ball (0 : Point l) 1) α Q
      (fun t ↦ ‖w t‖) ∧ {t ∈ J | ‖x t - α (Q t)‖ = ‖w t‖} ∈ 𝓓 := by
  have he : d = dim l ⟨q,hq⟩ := Subtype.ext hd
  subst d
  change Point (l + q) ≃ₗᵢ[ℝ] Point (l + q) at R
  change ℝ → Point (l + q) at x
  let E := Metric.ball (0 : Point l) 1
  let Q := fun t ↦ E.indicator id (b t)
  let α := R.symm ∘ fun u ↦ concatenate u (h u)
  have hdef : S.DefMap E α := rotate_defMap (graph_on_ball hq hh) R.symm
  have hdist (u v : Point l) : dist u v ≤ dist (α u) (α v) := by
    simp only [α, Function.comp_apply, R.symm.isometry.dist_eq, dist_eq_norm, Fourth.cat_sub]
    exact Fourth.norm_first _ _
  have hD : J ∩ b ⁻¹' E ∈ 𝓓 := by
    apply ht.upward (hb0 1 one_pos) _ inter_subset_left
    exact fun t h ↦ ⟨h.1, Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact h.2)⟩
  obtain ⟨hmap, htype, hclear⟩ := replace_base ht hb hc hD
  have heq : {t ∈ J | ‖x t - α (Q t)‖ = ‖w t‖} ∈ 𝓓 := by
    refine ht.upward hD ?_ (fun _ h ↦ h.1)
    rintro t ⟨htJ, hE⟩
    have he : R (x t) = concatenate (b t) (h (b t) + w t) := PiLp.ext fun i ↦ (hv t htJ).2 i i rfl
    refine ⟨htJ, ?_⟩
    have hq' : Q t = b t := indicator_of_mem hE _
    change ‖x t - R.symm (concatenate (Q t) (h (Q t)))‖ = ‖w t‖
    rw [hq', ← R.norm_map, map_sub, he, R.apply_symm_apply]
    change ‖concatenate (b t) (h (b t) + w t) - concatenate (b t) (h (b t))‖ = ‖w t‖
    rw [Fourth.cat_sub, sub_self, add_sub_cancel_left, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      Fourth.norm_cat, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
  refine ⟨α, Q, ⟨ht, S.domain hdef, ?_, ?_, hdef, ?_, hmap, htype,
    fun _ _ ↦ norm_nonneg _, hclear, ?_, ?_⟩, heq⟩
  · obtain ⟨K, hK⟩ := LowerGraph.graph_lip (q := ⟨q,hq⟩) hlip
    exact (R.symm.isometry.lipschitzWith.comp hK).isBounded_image Metric.isBounded_ball
  · intro u _ v _ h
    exact dist_le_zero.mp (by simpa only [h, dist_self] using hdist u v)
  · exact ⟨1, zero_le_one, fun u _ v _ ↦ by rw [one_mul]; exact hdist u v⟩
  · intro ε hε
    simpa only [sub_zero, Real.norm_of_nonneg (norm_nonneg _)] using hw0 ε hε
  · exact ht.upward heq (fun _ h ↦ ⟨h.1, h.2.le⟩) (fun _ h ↦ h.1)

#print axioms replace_base
#print axioms new_reference

/-- Proposition 2.52 (nri:s2:blocks), eq:rank-short. With the ambient
dimension equal to l + j, a rank-j bound excludes a fixed chain length. -/
theorem short {d j : ℕ+} {x : ℝ → Point d} {A : Set (Point d)}
    {hj : j ≤ d} {hne : J.Nonempty} {ho : IsOpen J} {hi : J.OrdConnected}
    (hr : RankBound S d j J x hj hne ho hi) (hd : d.val = l + j.val) (ha : S.DefSet A)
    {E : Set (Point l)} {α : Point l → Point d} {Q : ℝ → Point l} {ξ : ℝ → ℝ}
    (href : ReferenceData S (d := d) J x 𝓓 E α Q ξ) :
    ∃ D ∈ 𝓓, ∃ r : ℕ+, ∀ I, IsBlock J I → I ⊆ D → chains x A I (r.val + 1) = ∅ := by
  have he : l = d.val - j.val := by omega
  subst l
  obtain ⟨D, hD, r, hb⟩ := hr 𝓓 A ha E α Q ξ href
  refine ⟨D, hD, r, fun I hI hsub ↦ Set.not_nonempty_iff_eq_empty.mp ?_⟩
  intro h
  have hu : r.val + 1 ≤ r.val := hb ⟨_, Nat.succ_pos _⟩ I hI hsub h
  exact (Nat.not_succ_le_self _ hu)

/-- Proposition 2.52 (nri:s2:blocks), eq:rank-short. A strictly larger
base would produce a short-chain bound at j = d − l below k, contradicting
unbounded alternation on the original, unrotated family. -/
theorem dimension_eq {d k : ℕ+} {m : ℕ} {x : ℝ → Point d} {A : Set (Point d)}
    {hne : J.Nonempty} {ho : IsOpen J} {hi : J.OrdConnected}
    (hd : d.val = m + k.val) (ha : S.DefSet A) (hu : UnboundedAlternation J 𝓓 x A)
    (hprev : ∀ (j : ℕ+) (_ : j < k) (hj : j ≤ d), RankBound S d j J x hj hne ho hi)
    (hl : m ≤ l) (hl' : l + 2 ≤ d.val)
    {E : Set (Point l)} {α : Point l → Point d} {Q : ℝ → Point l} {ξ : ℝ → ℝ}
    (href : ReferenceData S (d := d) J x 𝓓 E α Q ξ) :
    d.val - l = k.val ∧ l = m := by
  let j : ℕ+ := ⟨d.val - l, by omega⟩
  have he : j.val = d.val - l := rfl
  have hk : j.val ≤ k.val := by omega
  have hge : k.val ≤ j.val := by
    by_contra! h
    have hj : j ≤ d := show j.val ≤ d.val by omega
    obtain ⟨D, hD, r, hs⟩ := short (hprev j h hj) (l := l) (by omega) ha href
    obtain ⟨I, hI, hsub, hc⟩ := hu D hD (r.val + 1) (Nat.succ_pos _)
    exact hc.ne_empty (hs I hI hsub)
  omega

/-- Proposition 2.52 (nri:s2:blocks), eq:rank-vertical. Rewrite the number
of base and normal coordinates, including all their dependent functions. -/
theorem package {m : ℕ} {k : ℕ+} {𝓕 : Set (Set ℝ)}
    {x : ℝ → Point (dim m k)} {A : Set (Point (dim m k))}
    (hl : l = m) (hq : q = k.val) (R : Point (dim m k) ≃ₗᵢ[ℝ] Point (dim m k))
    (hs : 𝓕 ⊆ 𝓓) (hm : MaximalTimeFilter (d := dim m k) J 𝓓 x A)
    (hr : MaximalTimeFilter (d := dim m k) J 𝓓 (R ∘ x) (R '' A))
    (hh : S.DefMap univ h) (hlip : ∃ K, LipschitzWith K h)
    (hbc : ContinuousOn b J) (hwc : ContinuousOn w J) (h0 : h 0 = 0)
    (hv : ∀ t ∈ J, SplitCoords (R (x t)) (b t) (h (b t) + w t))
    (hb : CompleteOpenType S J 𝓓 J b) (hc : Clearance S 𝓓 J b (fun t ↦ ‖w t‖))
    (hz : {t ∈ J | w t = 0} ∉ 𝓓) (hn : NoLimitingDirection 𝓓 J w)
    (hb0 : HasLimit 𝓓 J b 0) (hw0 : HasLimit 𝓓 J w 0)
    (hl0 : HasLimit 𝓓 J (fun t ↦ concatenate (b t) (w t)) 0) :
    Nonempty (ExactGraph S m k J x 𝓕 A) := by
  subst l q
  exact ⟨⟨𝓓, R, h, b, w, hs, hm, hr, hh, hlip, hbc, hwc, h0,
    fun t ht ↦ PiLp.ext fun i ↦ (hv t ht).2 i i rfl, hb, hc, hz, hn, hb0, hw0, hl0⟩⟩

#print axioms short
#print axioms dimension_eq
#print axioms package
end RankExact

/-- Proposition 2.52 (nri:s2:blocks), eq:rank-filters through eq:rank-short.
The minimal graph obtained from Lemma 2.44 has exactly m base coordinates.
The same filter is maximal for the original and rotated observations. -/
theorem rank_exact (hmin : MinimalGraphStatement) {S : OMinimal} {m : ℕ} {k : ℕ+}
    {L ε : ℝ} {β : ℚ} {M : Point (dim m k) → Mat (dim m k)}
    {Ω : Set (Point (dim m k))} {F : Point (dim m k) → ℝ}
    {X : Point (dim m k) → Point (dim m k)}
    {J : Set ℝ} {x : ℝ → Point (dim m k)} {𝓕 : Set (Set ℝ)}
    {A : Set (Point (dim m k))}
    (f : LocalFlow S (dim m k) L ε β M Ω F X J x)
    (href : Reference S (dim m k) J x Ω 𝓕 m k) (hA : S.DefSet A)
    (_h2 : 2 ≤ k.val) (ha : UnboundedAlternation J 𝓕 x A)
    (hprev : ∀ (j : ℕ+) (hj : j < k), RankBound S (dim m k) j J x
      (show j.val ≤ m + k.val from (show j.val ≤ k.val from hj.le).trans (Nat.le_add_left _ _))
      f.interval.1 f.interval.2.1 f.interval.2.2) :
    Nonempty (ExactGraph S m k J x 𝓕 A) := by
  obtain ⟨E, γ, Q, ξ, hdata⟩ := href.2.2
  obtain ⟨𝓓, hsub, hmax⟩ := rank_maximal (d := dim m k) hdata.time ha
  have hm : MaximalTimeFilter (d := dim m k) J 𝓓 x A := by
    simpa using! hmax (LinearIsometryEquiv.refl ℝ _)
  obtain ⟨l, hld, R, h, b, w, hh, hlip, hbc, hwc, hl, hl', h0, hv, hb, hc, hz, hn⟩ :=
    hmin S (dim m k) J x Ω 𝓕 m k A 𝓓 ⟨href, hA, hsub, hm⟩
  have hd := (Nat.add_sub_of_le hld).symm
  have hlim := RankExact.joint_limit hm.toIsTimeFilter f.endpoint hd R
    hlip.choose_spec.continuous h0 hv
  obtain ⟨hb0, hw0⟩ := RankExact.limits hm.toIsTimeFilter hlim
  obtain ⟨α, q, href', _⟩ := RankExact.new_reference (d := dim m k) hm.toIsTimeFilter hd
    (by omega) R hh hlip hv hb hc hb0 hw0
  obtain ⟨hk, he⟩ := RankExact.dimension_eq (d := dim m k) (k := k) (m := m)
    (hne := f.interval.1) (ho := f.interval.2.1) (hi := f.interval.2.2)
    rfl hA hm.unbounded (fun j hj _ ↦ hprev j hj) hl hl' href'
  exact RankExact.package he hk R hsub hm (hmax R) hh hlip hbc hwc h0 hv hb hc hz hn hb0 hw0 hlim

#print axioms rank_exact

end DefinableGradient
