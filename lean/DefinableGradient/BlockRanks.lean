module

public import DefinableGradient.RankReduction

/-! # Least failing rank in the proof of Theorem 2.22 -/
@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.BlockRanks
open Blocks NormalChart Time

/-- Theorem 2.22 (nri:block), the data after applying Proposition 2.52 at order three.
The rank bounds for all strictly smaller positive ranks concern the original trajectory. -/
structure ReducedChart where
  S : OMinimal
  m : ℕ
  k : ℕ+
  atLeastTwo : 2 ≤ k.val
  L : ℝ
  ε : ℝ
  β : ℚ
  M : Point (dim m k) → Mat (dim m k)
  Ω : Set (Point (dim m k))
  F : Point (dim m k) → ℝ
  X : Point (dim m k) → Point (dim m k)
  J : Set ℝ
  x : ℝ → Point (dim m k)
  𝓕 : Set (Set ℝ)
  A : Set (Point (dim m k))
  flow : LocalFlow S (dim m k) L ε β M Ω F X J x
  definable : S.DefSet A
  previous : ∀ (j : ℕ+) (hj : j < k), RankBound S (dim m k) j J x
      (show j.val ≤ m + k.val from (show j.val ≤ k.val from hj.le).trans (Nat.le_add_left _ _))
      flow.interval.1 flow.interval.2.1 flow.interval.2.2
  chart : RankChart S m k 3 ε β M J x 𝓕 A

variable {S : OMinimal} {d : ℕ+} {L ε : ℝ} {β : ℚ} {M : Point d → Mat d}
  {Ω : Set (Point d)} {F : Point d → ℝ} {X : Point d → Point d}
  {J : Set ℝ} {x : ℝ → Point d}

/-- Theorem 2.22 (eq:return-ranks). The rank-one bound follows from Corollary 2.48. -/
theorem rank_one (hs : StartStatement) (f : LocalFlow S d L ε β M Ω F X J x)
    (hd : (1 : ℕ+) ≤ d) :
    RankBound S d 1 J x hd f.interval.1 f.interval.2.1 f.interval.2.2 := by
  intro 𝓕 A hA E γ Q ξ href
  apply hs S d J x Ω 𝓕 (d.val - (1 : ℕ+).val) 1 _ rfl A hA
  exact ⟨⟨L, ε, β, M, F, X, f⟩, (Nat.sub_add_cancel (show (1 : ℕ+).val ≤ d.val from hd)).symm,
    E, γ, Q, ξ, href⟩

/-- Theorem 2.22 (eq:return-ranks). Minimize over the positive ranks at most d
where the bound fails, retaining every smaller rank bound for the same trajectory. -/
theorem least_failure (hs : StartStatement) (f : LocalFlow S d L ε β M Ω F X J x)
    (hfail : ∃ (k : ℕ+) (hk : k ≤ d),
      ¬RankBound S d k J x hk f.interval.1 f.interval.2.1 f.interval.2.2) :
    ∃ (j : ℕ+) (hj : j ≤ d), 2 ≤ j.val ∧
      ¬RankBound S d j J x hj f.interval.1 f.interval.2.1 f.interval.2.2 ∧
      ∀ (i : ℕ+) (hi : i < j),
        RankBound S d i J x (hi.le.trans hj) f.interval.1 f.interval.2.1 f.interval.2.2 := by
  let bad : Set ℕ+ := {j | ∃ hj : j ≤ d,
    ¬RankBound S d j J x hj f.interval.1 f.interval.2.1 f.interval.2.2}
  obtain ⟨j, ⟨hj, hbad⟩, hmin⟩ :=
    (measure (fun j : ℕ+ ↦ j.val)).wf.has_min bad hfail
  refine ⟨j, hj, ?_, hbad, ?_⟩
  · have hne : j ≠ 1 := by
      rintro rfl
      exact hbad (rank_one hs f hj)
    have hne' : j.val ≠ 1 := fun h ↦ hne (Subtype.ext h)
    exact lt_of_le_of_ne j.property hne'.symm
  · intro i hi
    by_contra hn
    exact hmin i ⟨hi.le.trans hj, hn⟩ hi

/-- Theorem 2.22 (eq:return-reference). Extract fresh reference witnesses from
a failed bound. The prefix of any longer chain gives the required length. -/
theorem witnesses (f : LocalFlow S d L ε β M Ω F X J x)
    {j : ℕ+} {hj : j ≤ d}
    (hbad : ¬RankBound S d j J x hj f.interval.1 f.interval.2.1 f.interval.2.2) :
    ∃ (𝓖 : Set (Set ℝ)) (A : Set (Point d)) (E : Set (Point (d.val - j.val))), ∃ γ Q ξ,
      S.DefSet A ∧ ReferenceData S (d := d) J x 𝓖 E γ Q ξ ∧ UnboundedAlternation J 𝓖 x A := by
  unfold RankBound at hbad
  push Not at hbad
  obtain ⟨𝓖, A, hA, E, γ, Q, ξ, href, hn⟩ := hbad
  refine ⟨𝓖, A, E, γ, Q, ξ, hA, href, ?_⟩
  by_contra h
  exact hn (bounded_of_not_unbounded h)

/-- Theorem 2.22 (eq:return-extensions). Rewrite the ambient dimension together
with all the trajectory and reference data, then apply Proposition 2.52 at p = 3. -/
theorem chart_at_rank (hr : RankReductionStatement) (f : LocalFlow S d L ε β M Ω F X J x)
    {m : ℕ} {k : ℕ+} (hd : d.val = m + k.val) (hk : k ≤ d) (h2 : 2 ≤ k.val)
    (hprev : ∀ (j : ℕ+) (hj : j < k),
      RankBound S d j J x (hj.le.trans hk) f.interval.1 f.interval.2.1 f.interval.2.2)
    {𝓖 : Set (Set ℝ)} {A : Set (Point d)} {E : Set (Point m)} {γ : Point m → Point d}
    {Q : ℝ → Point m} {ξ : ℝ → ℝ} (hA : S.DefSet A)
    (href : ReferenceData S (d := d) J x 𝓖 E γ Q ξ) (ha : UnboundedAlternation J 𝓖 x A) :
    Nonempty ReducedChart := by
  have he : d = dim m k := Subtype.ext hd
  subst d
  obtain ⟨C⟩ := hr S m k L ε β M Ω F X J x 𝓖 f E γ Q ξ href A hA h2 ha hprev 3 (by decide)
  exact ⟨⟨S, m, k, h2, L, ε, β, M, Ω, F, X, J, x, 𝓖, A, f, hA, hprev, C⟩⟩

/-- Theorem 2.22 (eq:return-extensions). The chart's maximal time filter also
has unbounded alternation and is maximal for the original unrotated observations. -/
theorem ReducedChart.maximal_unrotated (C : ReducedChart) :
    MaximalTimeFilter (d := dim C.m C.k) C.J C.chart.𝓓 C.x C.A := by
  let R := C.chart.R
  have h := C.chart.maximal
  exact ⟨h.toIsTimeFilter, (rotated_alternation R C.x C.A C.J C.chart.𝓓).mp h.unbounded,
    fun 𝓗 hs ht hu ↦ h.maximal 𝓗 hs ht ((rotated_alternation R C.x C.A C.J 𝓗).mpr hu)⟩

/-- Theorem 2.22 (nri:block). A failure at any rank yields the configuration
of Proposition 2.52 at the least failing rank and complementary dimension d − j. -/
theorem chart_of_failure (hs : StartStatement) (hr : RankReductionStatement)
    (f : LocalFlow S d L ε β M Ω F X J x)
    (hfail : ∃ (k : ℕ+) (hk : k ≤ d),
      ¬RankBound S d k J x hk f.interval.1 f.interval.2.1 f.interval.2.2) :
    Nonempty ReducedChart := by
  obtain ⟨j, hj, h2, hbad, hprev⟩ := least_failure hs f hfail
  obtain ⟨𝓖, A, E, γ, Q, ξ, hA, href, ha⟩ := witnesses f hbad
  have hd := (Nat.sub_add_cancel (show j.val ≤ d.val from hj)).symm
  exact chart_at_rank hr f hd hj h2 hprev hA href ha

/-- Theorem 2.22 (nri:block). Eliminate the possibility of a least failing rank
once the contradiction for the chart configuration has been proved. -/
theorem all_ranks (hs : StartStatement) (hr : RankReductionStatement)
    (hn : ∀ _ : ReducedChart, False) (f : LocalFlow S d L ε β M Ω F X J x) :
    ∀ (k : ℕ+) (hk : k ≤ d),
      RankBound S d k J x hk f.interval.1 f.interval.2.1 f.interval.2.2 := by
  intro k hk
  by_contra h
  obtain ⟨C⟩ := chart_of_failure hs hr f ⟨k, hk, h⟩
  exact hn C

/-- Theorem 2.22 (nri:block), conditional on Corollary 2.48, Proposition 2.52,
and the contradiction for the reduced chart. Apply rank k to the original witnesses. -/
theorem block_of_no_chart (hs : StartStatement) (hr : RankReductionStatement)
    (hn : ∀ _ : ReducedChart, False) : BlockAssertionStatement := by
  rintro S d J x Ω 𝓕 m k ⟨⟨L, ε, β, M, F, X, f⟩, he, E, γ, Q, ξ, href⟩ A hA
  have hk : k ≤ d := show k.val ≤ d.val from by omega
  have hb := all_ranks hs hr hn f k hk
  have hdim : m = d.val - k.val := by omega
  subst m
  exact hb 𝓕 A hA E γ Q ξ href

#print axioms ReducedChart
#print axioms rank_one
#print axioms least_failure
#print axioms witnesses
#print axioms chart_at_rank
#print axioms ReducedChart.maximal_unrotated
#print axioms chart_of_failure
#print axioms all_ranks
#print axioms block_of_no_chart
end DefinableGradient.BlockRanks
