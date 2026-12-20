module

public import DefinableGradient.NormalChart
public import DefinableGradient.RankOne
public import DefinableGradient.Rotation

/-! # The reduction at the first failing rank -/

@[expose] public section
noncomputable section
open Set
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient
open Time Blocks NormalChart

/-- Proposition 2.52 (nri:s2:blocks). The chart data, including all fifteen
conclusions. The ambient dimension is the positive integer m + k. -/
structure RankChart (S : OMinimal) (m : ℕ) (k p : ℕ+) (ε : ℝ) (β : ℚ)
    (M₀ : Point (dim m k) → Mat (dim m k)) (J : Set ℝ) (x : ℝ → Point (dim m k))
    (𝓕 : Set (Set ℝ)) (A : Set (Point (dim m k))) where
  𝓓 : Set (Set ℝ)
  R : Point (dim m k) ≃ₗᵢ[ℝ] Point (dim m k)
  H : ℝ
  η : ℝ
  bounds : 1 ≤ H ∧ η ∈ Ioo (0 : ℝ) 1
  U : Set (Point m)
  T : Set (Point m × Point k)
  V : Set (Point (dim m k))
  domains : IsOpen U ∧ S.DefSet U ∧ IsOpen T ∧ T ⊆ U ×ˢ univ ∧
    S.DefSet ((fun z : Point m × Point k ↦ concatenate z.1 z.2) '' T) ∧ IsOpen V ∧ S.DefSet V
  h : Point m → Point k
  P : Point m → Point (dim m k)
  N : Point m → Matrix (Fin (dim m k)) (Fin k) ℝ
  Φ : Point m × Point k → Point (dim m k)
  invΦ : Point (dim m k) → Point m × Point k
  M : Point m → Mat (dim m k)
  g : Point m → Mat m
  δ : Point m → ℝ
  graph : S.DefMap U h ∧ ContDiffOn ℝ (↑p.val + 1) h U ∧ ∃ C, LipschitzOnWith C h U
  position : S.DefMap U P ∧ ContDiffOn ℝ (↑p.val + 1) P U ∧ MapsTo P U (Metric.ball 0 ε)
  frame : S.DefMap U (flatten ∘ N) ∧ ContDiffOn ℝ p.val N U
  chart : S.DefSet ((fun z : Point m × Point k ↦
    concatenate (concatenate z.1 z.2) (Φ z)) '' T) ∧ ContDiffOn ℝ p.val Φ T
  metrics : S.DefMap U (flatten ∘ M) ∧ ContDiffOn ℝ p.val M U ∧ S.DefMatrix U g
  distance : S.DefScalar U δ ∧ MapsTo δ U (Ioc 0 1)
  larger : 𝓕 ⊆ 𝓓
  maximal : MaximalTimeFilter (d := dim m k) J 𝓓 (R ∘ x) (R '' A)
  graph_eq : ∀ u ∈ U, P u = concatenate u (h u)
  metric_eq : ∀ u ∈ U, ∀ w,
    Matrix.toEuclideanLin (M u) (R w) = R (Matrix.toEuclideanLin (M₀ (R.symm (P u))) w)
  base_eq : ∀ u ∈ U, g u = (jacobian P u).transpose * M u * jacobian P u
  dist_eq : ∀ u ∈ U, δ u = sInf (insert 1 ((fun y ↦ ‖u - y‖) '' Uᶜ))
  frame_eq : ∀ u ∈ U, (N u).transpose * M u * jacobian P u = 0 ∧
    (N u).transpose * M u * N u = 1
  control : ∀ u ∈ U, ‖g u‖ + ‖(g u)⁻¹‖ + δ u *
    (‖iteratedFDeriv ℝ 2 P u‖ + ‖fderiv ℝ N u‖) ≤ H
  origin : 0 < m → 0 ∉ U
  derivative : ∀ u ∈ U \ {0}, ‖fderiv ℝ M u‖ ≤ H * ‖u‖ ^ ((β : ℝ) - 1)
  inverse : MapsTo Φ T V ∧ MapsTo invΦ V T ∧ LeftInvOn invΦ Φ T ∧ RightInvOn invΦ Φ V ∧
    ContDiffOn ℝ p.val invΦ V
  affine : ∀ z ∈ T, Φ z = P z.1 + Matrix.toEuclideanLin (N z.1) z.2
  collar : ∀ u ∈ U, ∀ v, ‖v‖ < η * δ u → (u, v) ∈ T
  failure : ∃ D ∈ 𝓓, ∃ (B : ℝ → Point m) (w : ℝ → Point k),
    D = J ∩ (R ∘ x) ⁻¹' V ∧ ContDiffOn ℝ 1 (fun t ↦ (B t, w t)) D ∧
    MapsTo (fun t ↦ (B t, w t)) D T ∧ (∀ t ∈ D, (B t, w t) = invΦ (R (x t))) ∧
    CompleteOpenType S J 𝓓 D B ∧ Clearance S 𝓓 D B (fun t ↦ ‖w t‖) ∧
    HasLimit 𝓓 D (fun t ↦ concatenate (B t) (w t)) 0 ∧ {t ∈ D | w t = 0} ∉ 𝓓 ∧
    NoLimitingDirection 𝓓 D w

/-- Proposition 2.52 (nri:s2:blocks), full goal. The input metric and
radius are shared with the output, so the local flow data are explicit. -/
def RankReductionStatement : Prop :=
  ∀ (S : OMinimal) (m : ℕ) (k : ℕ+) (L ε : ℝ) (β : ℚ)
    (M : Point (dim m k) → Mat (dim m k)) (Ω : Set (Point (dim m k)))
    (F : Point (dim m k) → ℝ) (X : Point (dim m k) → Point (dim m k))
    (J : Set ℝ) (x : ℝ → Point (dim m k)) (𝓕 : Set (Set ℝ))
    (f : LocalFlow S (dim m k) L ε β M Ω F X J x),
  ∀ (E : Set (Point m)) γ Q ξ, ReferenceData S (d := dim m k) J x 𝓕 E γ Q ξ →
  ∀ A : Set (Point (dim m k)), S.DefSet A → 2 ≤ k.val → UnboundedAlternation J 𝓕 x A →
  (∀ (j : ℕ+) (hj : j < k), RankBound S (dim m k) j J x
      (show j.val ≤ m + k.val from (show j.val ≤ k.val from hj.le).trans (Nat.le_add_left _ _))
      f.interval.1 f.interval.2.1 f.interval.2.2) →
  ∀ p : ℕ+, 3 ≤ p.val → Nonempty (RankChart S m k p ε β M J x 𝓕 A)

/-- Proposition 2.52 (nri:s2:blocks), the invariance of the alternating chains. -/
theorem rotated_alternation {d : ℕ} (R : Point d ≃ₗᵢ[ℝ] Point d) (x : ℝ → Point d)
    (A : Set (Point d)) (J : Set ℝ) (𝓓 : Set (Set ℝ)) :
    UnboundedAlternation J 𝓓 (R ∘ x) (R '' A) ↔ UnboundedAlternation J 𝓓 x A := by
  have he : hit (R ∘ x) (R '' A) = hit x A := by
    funext t
    have hh : R (x t) ∈ R '' A ↔ x t ∈ A := by
      exact ⟨fun ⟨_, ha, he⟩ ↦ R.injective he ▸ ha, mem_image_of_mem _⟩
    unfold hit
    by_cases ht : x t ∈ A
    · rw [Set.indicator_of_mem (show (R ∘ x) t ∈ R '' A from hh.mpr ht),
        Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem (show (R ∘ x) t ∉ R '' A from mt hh.mp ht),
        Set.indicator_of_notMem ht]
  unfold UnboundedAlternation chains
  rw [he]

/-- Proposition 2.52 (nri:s2:blocks), eq:rank-maximal and clauses (i)–(ii)
for every rotation simultaneously. See `rank_reduction_original` for the chart construction. -/
theorem rank_maximal {d : ℕ+} {x : ℝ → Point d} {A : Set (Point d)} {J : Set ℝ}
    {𝓕 : Set (Set ℝ)} (ht : IsTimeFilter J 𝓕) (ha : UnboundedAlternation J 𝓕 x A) :
    ∃ 𝓓, 𝓕 ⊆ 𝓓 ∧ ∀ R : Point d ≃ₗᵢ[ℝ] Point d,
      MaximalTimeFilter (d := d) J 𝓓 (R ∘ x) (R '' A) := by
  obtain ⟨𝓓, hsub, h⟩ := maximal_alternation (d := d) ht ha
  refine ⟨𝓓, hsub, fun R ↦ ⟨h.toIsTimeFilter, (rotated_alternation R x A J 𝓓).mpr h.unbounded,
    fun 𝓖 hG hu hv ↦ h.maximal 𝓖 hG hu ((rotated_alternation R x A J 𝓖).mp hv)⟩⟩

#print axioms rotated_alternation
#print axioms rank_maximal
end DefinableGradient
