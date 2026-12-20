module

public import DefinableGradient.ClusterUnary
public import DefinableGradient.FiberDifferentiation
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The one-variable selection in the original cluster point argument -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Cluster

/-- Lemma 7.2 (lem:open-cluster, eq:cluster-unary).
Apply the o-minimal monotonicity theorem to a scalar coordinate near
zero. Its derivative has a fixed weak sign on the same open interval. -/
theorem monotone_sign {S : OMinimal} {f : ℝ → ℝ}
    (hf : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f (x 0))) :
    ∃ c : ℝ, ∀ᶠ u in 𝓝[>] (0 : ℝ), c * deriv f u = |deriv f u| := by
  obtain ⟨b, hb, _, hm⟩ := ScalarCounts.right_monotonicity hf
  have h : MonotoneOn f (Ioo 0 b) ∨ AntitoneOn f (Ioo 0 b) := by
    rcases hm with h | h | h
    · exact Or.inl h.monotoneOn
    · exact Or.inr h.antitoneOn
    · exact Or.inl fun u hu r hr _ ↦ (h u hu r hr).le
  rcases h with h | h
  · refine ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hb.1] with u hu
    rw [one_mul, ← derivWithin_of_isOpen isOpen_Ioo hu, abs_of_nonneg h.derivWithin_nonneg]
  · refine ⟨-1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hb.1] with u hu
    rw [neg_one_mul, ← derivWithin_of_isOpen isOpen_Ioo hu, abs_of_nonpos h.derivWithin_nonpos]

#print axioms monotone_sign

/-- Lemma 7.2 (lem:open-cluster, eq:cluster-unary).
Use the regularity and limits of Lemma 2.54 with v(u) = uσ(u).
Decompose the level set on the line and restrict to the common
interval of monotonicity of the components. The signed identities
are retained for the fundamental theorem of calculus. -/
theorem unary_control_original (S : OMinimal) {n : ℕ+} {A : Set ℝ}
    (ha : FiniteConvexUnion A)
    (σ : ℝ → Point n) (hbd : Bornology.IsBounded (σ '' Ioo 0 1))
    (hσ : S.DefMap (singletonCoord '' Ioo (0 : ℝ) 1) (fun z ↦ σ (z 0))) :
    ∃ b ∈ Ioo (0 : ℝ) 1, (Disjoint (Ioo 0 b) A ∨ Ioo 0 b ⊆ A) ∧
      ContDiffOn ℝ 1 σ (Ioo 0 b) ∧ (∀ u ∈ Ioo 0 b, u * ‖deriv σ u‖ ≤ 1 / 2) ∧
      (∀ i, ∀ u ∈ Ioo 0 b, ∀ r ∈ Ioo 0 b, 0 ≤ deriv σ u i * deriv σ r i) ∧
      ∃ c : Fin n → ℝ, ∀ i, ∀ u ∈ Ioo 0 b, c i * deriv σ u i = |deriv σ u i| := by
  let v := fun u : ℝ ↦ u • σ u
  obtain ⟨r, hr, _, hc, ht⟩ :=
    Unary.unary_original S n 1 zero_lt_one σ hbd hσ v (fun _ _ ↦ rfl)
  have hsmall : ∀ᶠ u in 𝓝[>] (0 : ℝ), u * ‖deriv σ u‖ ≤ 1 / 2 := by
    filter_upwards [ht.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with u hu
    exact ((le_add_of_nonneg_left (norm_nonneg _)).trans
      (le_add_of_nonneg_right (norm_nonneg _))).trans hu.le
  obtain ⟨s, hs, hA⟩ := stable_membership ha
  obtain ⟨f, hf, he⟩ := Unary.extend_coords S σ hσ
  choose c hsign using fun i ↦ monotone_sign (hf i)
  have hsigns : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ i, c i * deriv (f i) u = |deriv (f i) u| :=
    eventually_all.mpr hsign
  obtain ⟨t, ht', hall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hsmall.and hsigns)
  let b := min r (min s t)
  have hbr : b ≤ r := min_le_left _ _
  have hbs : b ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have hbt : b ≤ t := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : Ioo 0 b ⊆ Ioo 0 s := Ioo_subset_Ioo le_rfl hbs
  have hreg := hc.mono (Ioo_subset_Ioo le_rfl hbr)
  have hsg (i : Fin n) (u) (hu : u ∈ Ioo 0 b) : c i * deriv σ u i = |deriv σ u i| := by
    have heq : EqOn (f i) (fun x ↦ σ x i) (Ioo 0 b) := by
      intro x hx
      apply he i x
      rw [min_self]
      exact ⟨hx.1, hx.2.trans (hbr.trans_lt hr.2)⟩
    have hd := (hreg.differentiableOn one_ne_zero u hu).differentiableAt
      (isOpen_Ioo.mem_nhds hu)
    have h := (hall (Ioo_subset_Ioo le_rfl hbt hu)).2 i
    rwa [heq.deriv isOpen_Ioo hu, Unary.deriv_coords σ hd i] at h
  exact ⟨b, ⟨lt_min hr.1 (lt_min hs ht'), hbr.trans_lt hr.2⟩,
    hA.imp (fun h ↦ h.mono_left hsub) (fun h ↦ hsub.trans h), hreg,
    fun u hu ↦ (hall (Ioo_subset_Ioo le_rfl hbt hu)).1,
    fun i u hu r hr ↦ common_sign_product (hsg i u hu) (hsg i r hr), c, hsg⟩

#print axioms unary_control_original

end DefinableGradient.Cluster
