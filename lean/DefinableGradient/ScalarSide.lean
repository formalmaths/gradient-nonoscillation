module

public import DefinableGradient.ScalarMonotonicity
public import DefinableGradient.ScalarVelocityGraph
public import DefinableGradient.AmbientMetric

/-! # Monotonicity of the signed velocity on a one-sided interval -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.ScalarCounts
open Formula Minimum OMinimal

variable {S : OMinimal} {m : ℕ} {U : Set (Point m)} {h : Point m → ℝ}
  {Y : Point (m + 1) → Point (m + 1)}

/-- Lemma 2.39 (lem:scalar-crossing), the one-variable function to which
the monotonicity theorem is applied on each side of a section. -/
theorem signed_velocity_def (hY : S.DefMap univ Y) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 1 h U) (hf : S.DefScalar U h) {y : Point m} (hy : y ∈ U)
    (τ : Side) :
    S.DefScalar univ (fun x : Point 1 ↦ τ.val * velocity Y h y (τ.val * x 0)) := by
  apply scalar_of_test
  have ht := velocity_value_test (show 0 < 1 + 1 by decide) hY ho hc hf
    (show Tuple (fun _ : Point (1 + 1) ↦ y) from fun i ↦ Formula.const (y i))
    ((Formula.const τ.val).mul (first 1 1 0)) ((Formula.const τ.val).mul (second 1 1 0))
  apply iff_test ht
  intro z
  change (y ∈ U ∧ τ.val * last 1 1 z 0 = velocity Y h y (τ.val * fstCoord 1 1 z 0)) ↔
    (fstCoord 1 1 z ∈ univ ∧ last 1 1 z 0 = τ.val * velocity Y h y (τ.val * fstCoord 1 1 z 0))
  simp only [hy,mem_univ,true_and]
  rcases τ.property with hτ | hτ
  · simp [hτ,neg_eq_iff_eq_neg]
  · simp [hτ]

/-- Lemma 2.39 (lem:scalar-crossing). Fix the base,
index and side. Monotonicity of the signed velocity gives a subinterval
adjacent to zero with a single velocity sign. -/
theorem side_germ_monotonicity (hY : S.DefMap univ Y) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 1 h U) (hf : S.DefScalar U h) {y : Point m} (hy : y ∈ U)
    (τ : Side) :
    ∃ c : SignValue, ∀ᶠ t in 𝓝[>] (0 : ℝ), sideSign Y h y τ t = c := by
  let f := fun t : ℝ ↦ τ.val * velocity Y h y (τ.val * t)
  have hdef : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f (x 0)) :=
    S.defMap_subset one_pos one_pos (signed_velocity_def hY ho hc hf hy τ)
      (Arc.real_range S (convex_Icc _ _)) (subset_univ _)
  obtain ⟨a,ha,_,hm⟩ := right_monotonicity hdef
  obtain ⟨c,hc⟩ := sign_of_monotone_germ ha.1 hm
  exact ⟨c,hc.mono (fun _ hs ↦ Subtype.ext hs)⟩

#print axioms signed_velocity_def
#print axioms side_germ_monotonicity
end DefinableGradient.ScalarCounts
