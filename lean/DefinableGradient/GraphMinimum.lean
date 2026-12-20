module

public import DefinableGradient.GraphStatements
public import DefinableGradient.BlockRotateRank

/-!
# The least graph with no limiting normal direction

Lemma 2.44 (lem:minimal-graph). The lower-dimensional comparison uses
Lemma 2.43 as a hypothesis. The zero-set argument uses the complete base
type established separately by the wall argument.
-/

@[expose] public section
noncomputable section
open Set

namespace DefinableGradient
open Formula Minimum OMinimal Time Blocks

/-- Lemma 2.44 (lem:minimal-graph), all lower-dimensional graph displacements
have a limiting direction. The coordinate equation specifies the displacement
on J, so its extension outside J is immaterial. -/
def LowerDirections (S : OMinimal) (d : ℕ+) (J : Set ℝ) (x : ℝ → Point d)
    (𝓓 : Set (Set ℝ)) (l : ℕ) : Prop :=
  ∀ j : ℕ, j < l → ∀ (U : Point d ≃ₗᵢ[ℝ] Point d) (f : Point j → Point (d.val - j))
    (b : ℝ → Point j) (w : ℝ → Point (d.val - j)),
    S.DefMap univ f → (∃ C, LipschitzWith C f) →
    (∀ t ∈ J, SplitCoords (U (x t)) (b t) (f (b t) + w t)) → HasLimitingDirection 𝓓 J w

namespace GraphMinimum

variable {S : OMinimal} {d : ℕ+} {J : Set ℝ} {x : ℝ → Point d} {𝓓 : Set (Set ℝ)}

/-- Lemma 2.44 (lem:minimal-graph), membership in Λ, retaining the two
coordinate paths as witnesses for the displacement. -/
def Bad (S : OMinimal) (d : ℕ+) (J : Set ℝ) (x : ℝ → Point d) (𝓓 : Set (Set ℝ))
    (j : ℕ) : Prop :=
  j ≤ d.val ∧ ∃ (U : Point d ≃ₗᵢ[ℝ] Point d) (f : Point j → Point (d.val - j))
    (b : ℝ → Point j) (w : ℝ → Point (d.val - j)),
    S.DefMap univ f ∧ (∃ C, LipschitzWith C f) ∧
    (∀ t ∈ J, SplitCoords (U (x t)) (b t) (f (b t) + w t)) ∧ NoLimitingDirection 𝓓 J w

/-- Lemma 2.44 (lem:minimal-graph), the zero-dimensional target has no
unit vector, furnishing a graph at index d. -/
theorem full (S : OMinimal) (d : ℕ+) (J : Set ℝ) (x : ℝ → Point d) (𝓓 : Set (Set ℝ)) :
    Bad S d J x 𝓓 d.val := by
  have hz (z : Point (d.val - d.val)) : z = 0 := by
    ext i
    have := i.isLt
    omega
  refine ⟨le_rfl, LinearIsometryEquiv.refl ℝ _, fun _ ↦ 0, x, fun _ ↦ 0, ?_,
    ⟨0, by intro u v; simp⟩, ?_, ?_⟩
  · apply map_of_test
    apply iff_test (Test.true_test S _)
    intro t
    exact iff_of_true trivial ⟨mem_univ _, hz _⟩
  · intro t _
    refine ⟨by omega, fun i j hij ↦ ?_⟩
    have he : j = i.castAdd (d.val - d.val) := Fin.ext hij.symm
    rw [he]
    exact (Fin.append_left _ _ _).symm
  · rintro ⟨e, he, _⟩
    rw [hz e, norm_zero] at he
    exact zero_ne_one he

/-- Lemma 2.44 (lem:minimal-graph), choose the least element of Λ. -/
theorem least (S : OMinimal) (d : ℕ+) (J : Set ℝ) (x : ℝ → Point d) (𝓓 : Set (Set ℝ)) :
    ∃ l : ℕ, Bad S d J x 𝓓 l ∧ LowerDirections S d J x 𝓓 l := by
  classical
  have hn : ∃ j, Bad S d J x 𝓓 j := ⟨d.val, full S d J x 𝓓⟩
  have h := Nat.find_spec hn
  refine ⟨Nat.find hn, h, ?_⟩
  intro j hj U f b w hf hl he
  by_contra hno
  exact Nat.find_min hn hj ⟨hj.le.trans h.1, U, f, b, w, hf, hl, he, hno⟩

/-- Lemma 2.44 (lem:minimal-graph), the two continuous coordinate projections,
including the empty first or second block. -/
theorem projections {n l q : ℕ} (hd : n = l + q) :
    ∃ (B : Point n → Point l) (V : Point n → Point q),
      Continuous B ∧ Continuous V ∧ B 0 = 0 ∧ V 0 = 0 ∧
      ∀ z u v, SplitCoords z u v → B z = u ∧ V z = v := by
  subst n
  refine ⟨fstCoord l q, last l q, ?_, ?_, rfl, rfl, ?_⟩
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin l ↦ ℝ)).comp
    exact continuous_pi (fun i ↦ PiLp.continuous_apply _ _ (i.castAdd q))
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin q ↦ ℝ)).comp
    exact continuous_pi (fun i ↦ PiLp.continuous_apply _ _ (i.natAdd l))
  · intro z u v h
    have he : z = concatenate u v := PiLp.ext fun i ↦ h.2 i i rfl
    rw [he, fstCoord_concat, last_concat]
    trivial

#print axioms Bad
#print axioms full
#print axioms least
#print axioms projections
end GraphMinimum

#print axioms LowerDirections


namespace Failure

variable {S : OMinimal} {d : ℕ+} {J : Set ℝ} {x : ℝ → Point d}
    {Ω A : Set (Point d)} {𝓕 𝓓 : Set (Set ℝ)} {m : ℕ} {k : ℕ+}

/-- Lemma 2.44 (lem:minimal-graph), the error itself has clearance in the
larger filter, and the base retains complete open type. -/
theorem reference_lift (f : Failure S d J x Ω 𝓕 m k A 𝓓)
    {E : Set (Point m)} {γ : Point m → Point d} {Q : ℝ → Point m} {ξ : ℝ → ℝ}
    (h : ReferenceData S (d := d) J x 𝓕 E γ Q ξ) :
    CompleteOpenType S J 𝓓 J Q ∧ Clearance S 𝓓 J Q (fun t ↦ ‖x t - γ (Q t)‖) := by
  constructor
  · intro Y hY
    obtain ⟨hdec, hdim⟩ := h.complete Y hY
    exact ⟨hdec.imp (fun hx ↦ f.larger hx) (fun hx ↦ f.larger hx),
      fun hd ↦ f.larger (hdim hd)⟩
  · intro W hw ε hε
    apply f.larger
    refine h.time.upward (h.time.inter h.approximation (h.clearance W hw ε hε)) ?_
      (fun _ ht ↦ ht.1)
    exact fun _ ht ↦ ⟨ht.1.1, ht.1.2.trans_lt ht.2.2⟩

/-- Lemma 2.44 (lem:minimal-graph), Lemma 2.43 excludes a graph below the
reference dimension. -/
theorem graph_lower_bound (f : Failure S d J x Ω 𝓕 m k A 𝓓) (hlo : GraphLowerStatement)
    {l : ℕ} (R : Point d ≃ₗᵢ[ℝ] Point d) {h : Point l → Point (d.val - l)}
    (hh : S.DefMap univ h) (hlip : ∃ C, LipschitzWith C h)
    {Z : Point d → Point (d.val - l)}
    (hz : ∀ z u v, SplitCoords (R z) u v → Z z = v - h u)
    {w : ℝ → Point (d.val - l)} (he : EqOn w (Z ∘ x) J) (hn : NoLimitingDirection 𝓓 J w) :
    m ≤ l := by
  by_contra! hlt
  obtain ⟨_, hdim, E, γ, Q, ξ, hr⟩ := f.reference
  obtain ⟨hc, hcl⟩ := f.reference_lift hr
  have ht := f.maximal.toIsTimeFilter
  have hdir := hlo S d ⟨m, by omega⟩ l R hlt (show m ≤ d.val from by omega)
    J 𝓓 ht E hr.definableDomain γ hr.definable hr.injective hr.inverse x Q hr.range hc hcl
    h hh hlip Z hz
  apply hn
  obtain ⟨e, he', hlim⟩ := hdir
  refine ⟨e, he', fun ε hε ↦ ?_⟩
  obtain ⟨D, hD, hsub, h⟩ := hlim ε hε
  refine ⟨D, hD, hsub, fun t ht ↦ ?_⟩
  rw [he (hsub ht)]
  exact h t ht

/-- Lemma 2.44 (lem:minimal-graph), extract a minimum graph, its continuous
coordinate paths, the lower bound for its dimension and its value at zero. -/
theorem minimum (f : Failure S d J x Ω 𝓕 m k A 𝓓) (hlo : GraphLowerStatement) :
    ∃ l : ℕ, l ≤ d.val ∧ ∃ (R : Point d ≃ₗᵢ[ℝ] Point d)
      (h : Point l → Point (d.val - l)) (b : ℝ → Point l) (w : ℝ → Point (d.val - l)),
      S.DefMap univ h ∧ (∃ C, LipschitzWith C h) ∧ ContinuousOn b J ∧ ContinuousOn w J ∧
      m ≤ l ∧ h 0 = 0 ∧
      (∀ t ∈ J, SplitCoords (R (x t)) (b t) (h (b t) + w t)) ∧
      NoLimitingDirection 𝓓 J w ∧ LowerDirections S d J x 𝓓 l := by
  obtain ⟨l, ⟨hl, R, h, b, w, hh, hlip, he, hn⟩, hmin⟩ := GraphMinimum.least S d J x 𝓓
  obtain ⟨B, V, hcB, hcV, hB0, hV0, hBV⟩ :=
    GraphMinimum.projections (show d.val = l + (d.val - l) from by omega)
  let Z := fun z ↦ V (R z) - h (B (R z))
  have hz : ∀ z u v, SplitCoords (R z) u v → Z z = v - h u := by
    intro z u v h
    simp only [Z, (hBV _ _ _ h).1, (hBV _ _ _ h).2]
  have hb : EqOn b (B ∘ R ∘ x) J := fun _ ht ↦ (hBV _ _ _ (he _ ht)).1.symm
  have hw : EqOn w (Z ∘ x) J := by
    intro t ht
    rw [Function.comp_apply, hz _ _ _ (he t ht), add_sub_cancel_left]
  obtain ⟨L, ε, β, M, F, X, hf⟩ := f.reference.1
  have ht := f.maximal.toIsTimeFilter
  have hzcont : Continuous Z :=
    (hcV.comp R.continuous).sub (hlip.choose_spec.continuous.comp (hcB.comp R.continuous))
  have hbc := ((hcB.comp R.continuous).comp_continuousOn hf.path.continuousOn).congr hb
  have hwc := (hzcont.comp_continuousOn hf.path.continuousOn).congr hw
  refine ⟨l, hl, R, h, b, w, hh, hlip, hbc, hwc, f.graph_lower_bound hlo R hh hlip hz hw hn,
    ?_, he, hn, hmin⟩
  have hx : HasLimit 𝓓 J x 0 := by
    intro δ hδ
    obtain ⟨s, hs, h⟩ := hf.endpoint δ hδ
    refine ht.upward (ht.tail s hs) ?_ (fun _ ht ↦ ht.1)
    exact fun t ht ↦ ⟨ht.1, by rw [sub_zero]; exact h t ht.1 ht.2⟩
  have hlim {q : ℕ} (G : Point d → Point q) (hG : Continuous G) (v : ℝ → Point q)
      (he : EqOn v (G ∘ x) J) : HasLimit 𝓓 J v (G 0) := by
    intro δ hδ
    obtain ⟨r, hr, hd⟩ := Metric.continuousAt_iff.mp (hG.continuousAt (x := 0)) δ hδ
    refine ht.upward (hx _ hr) ?_ (fun _ ht ↦ ht.1)
    rintro t ⟨ht, hxt⟩
    rw [mem_ofPred_eq, he ht, Function.comp_apply, ← dist_eq_norm]
    exact ⟨ht, hd (by rwa [dist_eq_norm])⟩
  have hpair : HasLimit 𝓓 J b 0 ∧ HasLimit 𝓓 J w (-h 0) := by
    have hbl := hlim (B ∘ R) (hcB.comp R.continuous) b hb
    have hwl := hlim Z hzcont w hw
    simp only [Function.comp_apply, map_zero, hB0] at hbl
    simp only [Z, map_zero, hB0, hV0, zero_sub] at hwl
    exact ⟨hbl, hwl⟩
  by_contra h0
  apply hn
  apply direction_scale _ (-h 0) (neg_ne_zero.mpr h0) J 𝓓 ht J ht.self_mem w
    (fun _ ↦ 1) (fun _ _ ↦ one_pos)
  have hq : quotientValue w (fun _ ↦ 1) = w := by
    ext t
    simp [quotientValue]
  rw [hq]
  simpa only [quotientDomain, preimage_const_of_notMem
    (show (1 : ℝ) ∉ ({0} : Set ℝ) by simp), sdiff_empty] using hpair.2

#print axioms reference_lift
#print axioms graph_lower_bound
#print axioms minimum
end Failure


/-- Lemma 2.44 (lem:minimal-graph), intersect the rotated target with the
graph, then project to the base. This includes dimensions zero and d. -/
theorem GraphMinimum.target {S : OMinimal} {n l q : ℕ} (hd : n = l + q)
    {A : Set (Point n)} (ha : S.DefSet A) {h : Point l → Point q}
    (hh : S.DefMap univ h) :
    ∃ H : Set (Point l), S.DefSet H ∧ ∀ z u, SplitCoords z u (h u) → (z ∈ A ↔ u ∈ H) := by
  subst n
  let G := (fun u ↦ concatenate u (h u)) '' univ
  have hg : Test S (fun z ↦ z ∈ G) := hh
  have ht : Test S (fun z ↦ z ∈ A) := ha
  have hdef : S.DefSet (G ∩ A) := hg.conj ht
  refine ⟨_, S.project (n := l) (m := q) hdef, ?_⟩
  intro z u hz
  have he : z = concatenate u (h u) := PiLp.ext fun i ↦ hz.2 i i rfl
  subst z
  constructor
  · intro ha
    exact ⟨_, ⟨⟨u, mem_univ _, rfl⟩, ha⟩, fstCoord_concat _ _⟩
  · rintro ⟨_, ⟨⟨v, _, rfl⟩, hv⟩, he⟩
    rw [fstCoord_concat] at he
    rwa [← he]

/-- Lemma 2.44 (lem:minimal-graph), after the complete base type is available,
a two-term chain rules out a late zero set and hence rules out l = d. -/
theorem Failure.graph_nonzero {S : OMinimal} {d : ℕ+} {J : Set ℝ} {x : ℝ → Point d}
    {Ω A : Set (Point d)} {𝓕 𝓓 : Set (Set ℝ)} {m : ℕ} {k : ℕ+}
    (f : Failure S d J x Ω 𝓕 m k A 𝓓) {l : ℕ} (hl : l ≤ d.val)
    (R : Point d ≃ₗᵢ[ℝ] Point d) {h : Point l → Point (d.val - l)}
    {b : ℝ → Point l} {w : ℝ → Point (d.val - l)} (hh : S.DefMap univ h)
    (hcoord : ∀ t ∈ J, SplitCoords (R (x t)) (b t) (h (b t) + w t))
    (hb : CompleteOpenType S J 𝓓 J b) :
    {t ∈ J | w t = 0} ∉ 𝓓 ∧ l < d.val := by
  have ht := f.maximal.toIsTimeFilter
  obtain ⟨H, hH, htest⟩ := GraphMinimum.target (show d.val = l + (d.val - l) from by omega)
    (rotate_defSet f.target R) hh
  obtain ⟨D, hD, hs⟩ : ∃ D ∈ 𝓓, ∀ s ∈ D, ∀ t ∈ D, b s ∈ H ↔ b t ∈ H := by
    rcases (hb H hH).1 with h | h
    · exact ⟨_, h, fun _ hs _ ht ↦ iff_of_true hs.2 ht.2⟩
    · exact ⟨_, h, fun _ hs _ ht ↦
        iff_of_false (fun hx ↦ hs.2 ⟨hs.1, hx⟩) (fun hx ↦ ht.2 ⟨ht.1, hx⟩)⟩
  let Z := {t ∈ J | w t = 0}
  have he (t : ℝ) (ht : t ∈ Z) : x t ∈ A ↔ b t ∈ H := by
    have hc := hcoord t ht.1
    rw [ht.2, add_zero] at hc
    exact (R.injective.mem_set_image).symm.trans (htest _ _ hc)
  have hn : Z ∉ 𝓓 := by
    intro hz
    obtain ⟨I, _, hi, t, hmem, _, hchain⟩ :=
      f.maximal.unbounded _ (ht.inter hD hz) 2 (by decide)
    have h0 := hi (hmem 0)
    have h1 := hi (hmem 1)
    have he' := (he _ h0.2).trans ((hs _ h0.1 _ h1.1).trans (he _ h1.2).symm)
    apply hchain 0 1 rfl
    unfold hit
    by_cases hm : x (t 0) ∈ A
    · rw [indicator_of_mem hm, indicator_of_mem (he'.mp hm)]
    · rw [indicator_of_notMem hm, indicator_of_notMem (mt he'.mpr hm)]
  refine ⟨hn, lt_of_le_of_ne hl ?_⟩
  intro hd
  apply hn
  refine ht.upward ht.self_mem ?_ (fun _ ht ↦ ht.1)
  intro t ht
  refine ⟨ht, ?_⟩
  ext i
  have := i.isLt
  omega

#print axioms GraphMinimum.target
#print axioms Failure.graph_nonzero

end DefinableGradient
