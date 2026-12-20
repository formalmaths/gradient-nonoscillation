module

public import DefinableGradient.MainStatements
public import DefinableGradient.TimeFilters
public import DefinableGradient.Blocks
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # The hypotheses of the induction and the open block assertion -/

@[expose] public section
noncomputable section
open Set
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient
open Time Blocks

/-- Definition 2.20(i) (def:base). The base is evaluated on the late set D. -/
def CompleteOpenType {m : ℕ} (S : OMinimal) (J : Set ℝ) (𝓕 : Set (Set ℝ))
    (D : Set ℝ) (Q : ℝ → Point m) : Prop :=
  ∀ E : Set (Point m), S.DefSet E →
    (D ∩ Q ⁻¹' E ∈ 𝓕 ∨ J \ (D ∩ Q ⁻¹' E) ∈ 𝓕) ∧
    (dimension E < (m : EReal) → J \ (D ∩ Q ⁻¹' E) ∈ 𝓕)

/-- Definition 2.20(ii) (def:base), for nonnegative errors on D. -/
def Clearance {m : ℕ} (S : OMinimal) (𝓕 : Set (Set ℝ)) (D : Set ℝ)
    (Q : ℝ → Point m) (ξ : ℝ → ℝ) : Prop :=
  ∀ W : Set (Point m), IsWall S W → ∀ ε : ℝ, 0 < ε →
    {t ∈ D | ξ t < ε * Metric.infDist (Q t) W} ∈ 𝓕

/-- Setting 2.6 (set:local), local trajectory with specified metric, potential
and field. The last condition is the zero limit of the nonnegative norm on J. -/
structure LocalFlow (S : OMinimal) (d : ℕ+) (L ε : ℝ) (β : ℚ) (M : Point d → Mat d)
    (Ω : Set (Point d)) (F : Point d → ℝ) (X : Point d → Point d)
    (J : Set ℝ) (x : ℝ → Point d) : Prop where
  hL : 0 < L
  hε : ε ∈ Ioc (0 : ℝ) 1
  hβ : β ∈ Ioc (0 : ℚ) 1
  continuousM : ContinuousOn M (Metric.ball 0 ε)
  definableM : S.DefMatrix (Metric.ball 0 ε) M
  metric : MetricValues (Metric.ball 0 ε) M
  annular : AnnularBound (d := d) (U := Metric.ball 0 ε) (fun z ↦ M z.val) 0 L ε β
  domain : Ω ⊆ Metric.ball 0 ε
  openDomain : IsOpen Ω
  definableDomain : S.DefSet Ω
  regular : ContDiffOn ℝ 1 F Ω
  bounded : Bornology.IsBounded (F '' Ω)
  definableF : S.DefScalar Ω F
  field : ∀ z ∈ Ω, X z = -metricGradient M F z
  interval : J.Nonempty ∧ IsOpen J ∧ J.OrdConnected
  path : ContDiffOn ℝ 1 x J
  range : MapsTo x J Ω
  flow : ∀ t ∈ J, HasDerivAt x (X (x t)) t
  endpoint : ∀ δ : ℝ, 0 < δ → ∃ s ∈ J, ∀ t ∈ J, s < t → ‖x t‖ < δ

/-- Setting 2.6 (set:local), retaining existence of the local data
when a conclusion only refers to the domain, interval and path. -/
def LocalTrajectory (S : OMinimal) (d : ℕ+) (J : Set ℝ) (x : ℝ → Point d)
    (Ω : Set (Point d)) : Prop :=
  ∃ L ε β M F X, LocalFlow S d L ε β M Ω F X J x

/-- Setting 2.21 (set:reference), reference data.
The lower Lipschitz inequality encodes Lipschitz continuity of the inverse on the image. -/
structure ReferenceData (S : OMinimal) {d : ℕ+} (J : Set ℝ) (x : ℝ → Point d)
    (𝓕 : Set (Set ℝ)) {m : ℕ} (E : Set (Point m)) (γ : Point m → Point d)
    (Q : ℝ → Point m) (ξ : ℝ → ℝ) : Prop where
  time : IsTimeFilter J 𝓕
  definableDomain : S.DefSet E
  bounded : Bornology.IsBounded (γ '' E)
  injective : InjOn γ E
  definable : S.DefMap E γ
  inverse : ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ E, ∀ b ∈ E, dist a b ≤ C * dist (γ a) (γ b)
  range : MapsTo Q J E
  complete : CompleteOpenType S J 𝓕 J Q
  nonneg : ∀ t ∈ J, 0 ≤ ξ t
  clearance : Clearance S 𝓕 J Q ξ
  vanishing : HasLimit 𝓕 J ξ 0
  approximation : {t ∈ J | ‖x t - γ (Q t)‖ ≤ ξ t} ∈ 𝓕

/-- Setting 2.21 (set:reference), with all reference witnesses quantified. -/
def Reference (S : OMinimal) (d : ℕ+) (J : Set ℝ) (x : ℝ → Point d)
    (Ω : Set (Point d)) (𝓕 : Set (Set ℝ)) (m : ℕ) (k : ℕ+) : Prop :=
  LocalTrajectory S d J x Ω ∧ d.val = m + k.val ∧
    ∃ E : Set (Point m), ∃ γ Q ξ, ReferenceData S (d := d) J x 𝓕 E γ Q ξ

/-- Theorem 2.22 (nri:block), the conclusion with its uniform order of quantifiers. -/
def BoundedChains {d : ℕ} (J : Set ℝ) (x : ℝ → Point d)
    (𝓕 : Set (Set ℝ)) (A : Set (Point d)) : Prop :=
  ∃ D ∈ 𝓕, ∃ M : ℕ+, ∀ (r : ℕ+) (I : Set ℝ), IsBlock J I → I ⊆ D →
    (chains x A I r).Nonempty → r ≤ M

/-- Theorem 2.22 (nri:block), proved in §6; see `block_original`. -/
def BlockAssertionStatement : Prop :=
  ∀ (S : OMinimal) (d : ℕ+) (J : Set ℝ) (x : ℝ → Point d)
    (Ω : Set (Point d)) (𝓕 : Set (Set ℝ)) (m : ℕ) (k : ℕ+),
    Reference S d J x Ω 𝓕 m k →
    ∀ A : Set (Point d), S.DefSet A → BoundedChains J x 𝓕 A

/-- Definition 2.51 (def:rank-bound), for j ≤ d on a nonempty open interval J. -/
def RankBound (S : OMinimal) (d j : ℕ+) (J : Set ℝ) (x : ℝ → Point d)
    (_hj : j ≤ d) (_hne : J.Nonempty) (_ho : IsOpen J) (_hi : J.OrdConnected) : Prop :=
  ∀ (𝓕 : Set (Set ℝ)) (A : Set (Point d)), S.DefSet A →
  ∀ (E : Set (Point (d.val - j.val))) γ Q ξ,
    ReferenceData S (d := d) J x 𝓕 E γ Q ξ → BoundedChains J x 𝓕 A

/-- Corollary 2.25 (cor:point-block), proved as `point_reference_original`. -/
def PointReferenceStatement : Prop :=
  ∀ (S : OMinimal) (d : ℕ+) (J : Set ℝ) (x : ℝ → Point d)
    (Ω : Set (Point d)), LocalTrajectory S d J x Ω →
    ∀ A : Set (Point d), S.DefSet A →
    ∃ s ∈ J, ∀ t ∈ J ∩ Ioi s, ∀ u ∈ J ∩ Ioi s, hit x A t = hit x A u

/-- Corollary 2.48 (cor:start), the case k = 1; see `start_original`. -/
def StartStatement : Prop :=
  ∀ (S : OMinimal) (d : ℕ+) (J : Set ℝ) (x : ℝ → Point d)
    (Ω : Set (Point d)) (𝓕 : Set (Set ℝ)) (m : ℕ) (k : ℕ+),
    Reference S d J x Ω 𝓕 m k → k = 1 →
    ∀ A : Set (Point d), S.DefSet A → BoundedChains J x 𝓕 A

end DefinableGradient
